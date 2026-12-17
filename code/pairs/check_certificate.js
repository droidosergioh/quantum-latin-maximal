"use strict";
// This program reads a proof as data. It does not import the generating code.
// The only external lemmas are the ones stated in the accompanying paper.
function verifyCertificate(data) {
  const {cutoff, records, base, starts} = data;
  function need(ok, what) { if (!ok) throw Error(what); }
  const pos = n => Number.isSafeInteger(n) && n > 0;
  const natural = n => pos(n) || n === 0;
  const times = (a,b) => {
    const n = a*b;
    need(natural(n), "unsafe product");
    return n;
  };
  const small = n => pos(n) && n < 1000000000;
  const valid2 = n => small(n) && n >= 3 && n !== 6;
  const valid3 = n => valid2(n) && n >= 4 && n !== 10;
  const valid4 = n => valid3(n) && n >= 5 && n !== 22;
  const incomplete = (m,d) => small(m) && small(d) && m >= 2*d && !(m===5 && d===1);
  const twoCompanions = n => [11,13,17,19,23,29,41].includes(n);
  const oneCompanion = n => twoCompanions(n) || n===7 || n===8;
  need(Object.keys(data).sort().join() === "base,cutoff,records,starts", "document shape");
  need(cutoff===1239 && base===120 && Array.isArray(starts) &&
       starts.length===base && Array.isArray(records), "claim mismatch");
  const proved = new Map(), stats = {};
  const code = (u,d) => u+"+"+d;
  let parents;
  function prior(u,d=0) {
    const key=code(u,d);
    need(small(u) && natural(d) && proved.has(key), "missing premise "+key);
    parents.push(key);
  }
  function weighted(b,k,h,w) {
    need(small(b) && b>=2 && valid3(k) && natural(h), "bad master");
    let sum=0, slots=0;
    const seen=new Set();
    need(Array.isArray(w), "weights");
    for (const pair of w) {
      need(Array.isArray(pair) && pair.length===2, "multiplicity format");
      const [x,t]=pair;
      need(pos(x) && pos(t) && !seen.has(x), "weights or multiplicities");
      seen.add(x);
      prior(b,x);
      sum+=times(x,t);
      slots+=t;
    }
    need(natural(sum) && sum===h && natural(slots) && slots<=k, "filling");
    if (slots<k) prior(b);
  }
  for (const record of records) {
    need(Array.isArray(record), "record");
    const [u,d,tag,...a]=record;
    need(small(u) && natural(d) && u+d < 1000000000 && (u>1 || tag==="unit"), "order");
    need(2*d <= u, "hole exceeds product-space bound");
    const key=code(u,d);
    need(!proved.has(key), "duplicate "+key);
    parents=[];
    const [b,t,v]=a;
    const complete = d===0;
    switch (tag) {
      case "unit":
        need(a.length===0 && u===1 && complete, "unit"); break;
      case "layer": {
        const [i,j,k,h]=a;
        need(a.length===4 && valid2(i) && valid4(k), "outer layers");
        need(h===0 ? valid2(j) : incomplete(j,h) && (h>1 || k===11 || k===13),
             "middle layer");
        need(times(times(i,k),j)===u && times(times(i,k),h)===d, "layer size");
        break;
      }
      case "switch":
        need(complete && a.length===2 && oneCompanion(b) && twoCompanions(t) &&
             times(b,t)===u, "switch factors");
        break;
      case "delete":
        need(d===1 && !a.length, "singleton"); prior(u+1); break;
      case "inflate":
        need(a.length===3 && small(b) && b>=2 && incomplete(t,v)
             && times(b,t)===u && times(b,v)===d, "incomplete classical pair");
        prior(b); break;
      case "scale":
        need(a.length===3 && b>=2 && small(t) && valid2(v)
             && times(b,v)===u && times(t,v)===d, "scaled hole");
        prior(b,t); break;
      case "weigh":
        need(a.length===3 && d>0 && times(b,t)===u, "ordinary order");
        weighted(b,t,d,v); break;
      case "fill":
        need(a.length===2 && complete && b>=2 && pos(t) && b+t===u, "hole");
        prior(b,t); prior(t); break;
      default:
        throw Error("unknown rule "+tag);
    }
    stats[tag]=(stats[tag] || 0)+1;
    proved.set(key,{record,parents});
  }
  let maxStart=0, finite=0;
  const tail=starts.map((row,residue)=>{
    need(Array.isArray(row) && row.length===3,"progression");
    const [k,h,w]=row;
    parents=[];
    prior(base);
    need(k>=11 && h%base===residue, "tail residue");
    weighted(base,k,h,w);
    if (h) prior(h);
    const first=times(base,k)+h;
    need(small(first),"start");
    maxStart=Math.max(maxStart,first);
    for (let n=first-base; n>=cutoff; n-=base) {
      need(proved.has(code(n,0)), "gap "+n);
      finite++;
    }
    return {first,k,h,w,parents};
  });
  const from=maxStart-base+1;
  need(maxStart===4214 && from===4095, "unexpected tail");
  return {cutoff,from,base,stats,proved,tail,finite};
}

// Extract a proof for a user-selected integer. BigInt keeps the tail exact.
function explainOrder(checked,target) {
  if (typeof target==="number" && !Number.isSafeInteger(target)) throw Error("unsafe order");
  const N=BigInt(target);
  const {cutoff,proved,base,tail}=checked;
  const lines=[], seen=new Set();
  function show(key) {
    if (seen.has(key)) return;
    const step=proved.get(key);
    if (!step) throw Error("missing "+key);
    step.parents.forEach(show);
    lines.push(step.record);
    seen.add(key);
  }
  if (N<BigInt(cutoff)) throw Error("Select an order at or above the certified cutoff");
  const row=tail[Number(N%BigInt(base))];
  if (N<BigInt(row.first)) show(N.toString()+"+0");
  else {
    const k=BigInt(row.k)+(N-BigInt(row.first))/BigInt(base);
    if (BigInt(base)*k+BigInt(row.h)!==N) throw Error("bad reconstruction");
    row.parents.forEach(show);
    lines.push([N.toString(),0,"progression",base,k.toString(),row.h,row.w]);
  }
  return lines;
}
if (typeof module!=="undefined" && module.exports) {
  module.exports={verifyCertificate,explainOrder};
  if (require.main===module) {
    const fs=require("fs"), path=require("path");
    const data=JSON.parse(fs.readFileSync(path.join(__dirname,"certificate.json"),"utf8"));
    const checked=verifyCertificate(data);
    console.log("Verified",checked.proved.size,"records",checked.stats);
    console.log("Finite targets below their progression starts", checked.finite);
    console.log("Every order from",checked.cutoff,"to",checked.from-1);
    console.log("All larger orders by",checked.base,"progressions");
    for (const n of process.argv.slice(2)) {
      if (!/^[0-9]+$/.test(n)) throw Error("Use positive integers");
      console.log("Order",n);
      for (const entry of explainOrder(checked,n)) console.log(JSON.stringify(entry));
    }
  }
}
