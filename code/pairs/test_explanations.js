"use strict";
// Check the proof extraction path as well as the decision procedure.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {verifyCertificate, explainOrder} = require("./check_certificate");
const data = JSON.parse(fs.readFileSync(path.join(__dirname, "certificate.json"), "utf8"));
const checked = verifyCertificate(data);
assert.equal(checked.proved.size, 1285);
assert.equal(checked.finite, 539);
let finite = 0, progressions = 0;

function test(n) {
  const row = checked.tail[Number(n%120n)];
  const steps = explainOrder(checked,n);
  const end = steps.at(-1);
  if (n < BigInt(row.first)) {
    assert.deepEqual(end.slice(0, 2), [Number(n),0]);
    ++finite;
  } else {
    assert.equal(end[0],String(n));
    assert.equal(end[2],"progression");
    assert.equal(BigInt(end[3])*BigInt(end[4])+BigInt(end[5]),n);
    assert(BigInt(end[4])>=11n);
    assert.equal(end[5],row.h);
    assert.deepEqual(end[6],row.w);
    ++progressions;
  }
  const seen = new Set();
  for (const step of steps) {
    const k = step[0]+"+"+step[1];
    assert(!seen.has(k));
    const node = step[2]==="progression" ? row : checked.proved.get(k);
    for (const parent of node.parents) assert(seen.has(parent));
    seen.add(k);
  }
}
for (let n=1239n; n<=4214n; ++n) test(n);
for (let j=0n; j<120n; ++j) test(120n*10n**100n+j);
assert.equal(finite, 539);
assert.equal(progressions, 2557);
assert.throws(() => explainOrder(checked,1238));
assert.throws(() => explainOrder(checked,Number.MAX_SAFE_INTEGER+1));
console.log("Proof extraction passed for",finite,"finite targets and",progressions,"progression targets.");
let rejected = 0;
function reject(change) {
  const copy = JSON.parse(JSON.stringify(data));
  change(copy);
  assert.throws(() => verifyCertificate(copy));
  ++rejected;
}
reject(d => {d.cutoff--;});
reject(d => {d.base++;});
reject(d => {d.starts[14][0]--;});
reject(d => {d.starts[0][0]=10;});
reject(d => {d.starts[2][1]++;});
reject(d => {d.starts.pop();});
reject(d => {d.records.push(d.records[0]);});
reject(d => {d.records=d.records.filter(r => r[0]!==1239 || r[1]!==0);});
reject(d => {d.records=d.records.filter(r => r[0]!==120 || r[1]!==0);});
for (const extra of [[66,0,"switch",6,11],[77,0,"switch",11,7],
                     [15,0,"layer",3,1,5,0],[63,21,"layer",3,3,7,1],
                     [75,15,"layer",3,5,5,1],[198,0,"layer",3,3,22,0],
                     [45,0,"layer",3,3,5,false],[1,0,"invented"]])
  reject(d => d.records.unshift(extra));
console.log("Rejected",rejected,"corruptions.");
