module

public import QuantumLatin.BaseColumns
public import QuantumLatin.BaseFields

/-! # The 18 ordinary six-coordinate CLASSICAL tables

Normalized data as in check_alt.py (SageMath small-design database).
Order 15, with a final untranslated coordinate, is separate.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase

def radix_12 : Radix (Fin 2 × Fin 6) := Radix.cons 2 (Radix.cyclic 6)

def table_12 : String :=
  "03728ba49651 " ++
  "0b5837196a42 " ++
  "04b75a213869 " ++
  "053b768a2194"

theorem pass_12 : radix_12.sixTest 1 0 table_12 = true := by decide +kernel

def radix_14 : Radix (Fin 7) := Radix.cyclic 7

def table_14 : String :=
  "628cb3179d50a40b768d31ac9425 " ++
  "db9c265043a18725d64a79c8130b " ++
  "98351a27db064c508b796ac314d2 " ++
  "5c397a640218bd4316dc72a5b980"

theorem pass_14 : radix_14.sixTest 2 0 table_14 = true := by decide +kernel

def radix_18 : Radix (Fin 3 × Fin 3) := Radix.cons 3 (Radix.cyclic 3)

def table_18 : String :=
  "0c85h17a3be6dg2f94f39b8ed1g04h56a72c " ++
  "0he1fc2gd63974a85bf50g31h4296ca7db8e " ++
  "08h73c51ad4eb29f6gg7be5f90d8c43a21h6 " ++
  "0g78c34b21a96fh5ed9b3hg2dc74e60a58f1"

theorem pass_18 : radix_18.sixTest 2 0 table_18 = true := by decide +kernel

def radix_20 : Radix (Fin 19) := Radix.cyclic 19

def table_20 : String :=
  "36g92df1-ae7c5b840hia " ++
  "5bgi1ec-9d804f73ah26i " ++
  "3i27cgb0f41-d98h6e5ai " ++
  "530d7c2b8h41-69gfeai6"

theorem pass_20 : radix_20.sixTest 1 1 table_20 = true := by decide +kernel

def radix_21 : Radix (Fin 21) := Radix.cyclic 21

def table_21 : String :=
  "0ha6b93ik524ejcgf17d8 " ++
  "09fa5k1j62edhcbi4738g " ++
  "07e1d2a3gkf5b8h4i9jc6 " ++
  "0fbdjc5ae48139g7ki26h"

theorem pass_21 : radix_21.sixTest 1 0 table_21 = true := by decide +kernel

def radix_24 : Radix (Fin 3 × Fin 2 × Fin 2 × Fin 2) := Radix.cons 3 (Radix.cons 2 (Radix.cons 2 (Radix.cyclic 2)))

def table_24 : String :=
  "0257ifna3h6kejbmdg8lc194 " ++
  "0b1a8g9h2d3ci5j4fnem7k6l " ++
  "0l3mcnfk1i2h9ead7546jbg8 " ++
  "0c487k3ganej6h2l1f5b9idm"

theorem pass_24 : radix_24.sixTest 1 0 table_24 = true := by decide +kernel

def radix_26 : Radix (Fin 21) := Radix.cyclic 21

def table_26 : String :=
  "0-86d3-j-h5a9-4-2i1ce7bfgk25adh " ++
  "0jc-fk8ega--74db92-3-61i5h3d4j9 " ++
  "03-152fdk-e6hga4--8-7c9jibkfde7 " ++
  "0id4--1-a62j-b-3fkc85ehg9754e7c"

theorem pass_26 : radix_26.sixTest 1 5 table_26 = true := by decide +kernel

def radix_28 : Radix (Fin 2 × Fin 2 × Fin 7) := Radix.cons 2 (Radix.cons 2 (Radix.cyclic 7))

def table_28 : String :=
  "0hpani5erb2q14m7dfck3gj96l8o " ++
  "0mfh1gc3nk42biaqejdlr6po8579 " ++
  "07jgq389orkadlhcn14bpi625mfe " ++
  "0jh5kdq84lf1gcniambp6e3r97o2"

theorem pass_28 : radix_28.sixTest 1 0 table_28 = true := by decide +kernel

def radix_30 : Radix (Fin 5 × Fin 5) := Radix.cons 5 (Radix.cyclic 5)

def table_30 : String :=
  "093-l-ajnhc6-48im1k-e-7bf25dgo45bhn " ++
  "0g42-c-a1ebom-k-5l97jh-f6d83nie3h6k " ++
  "0-e7ajmc-l-819og6-fd2k3i-54nhb3i8nd " ++
  "0k-j5ne94-8-2idmhc-6-a1lgf3bo7bcdea"

theorem pass_30 : radix_30.sixTest 1 5 table_30 = true := by decide +kernel

def radix_33 : Radix (Fin 33) := Radix.cyclic 33

def table_33 : String :=
  "0bpv9gor18methk75j4q32iwfdnlaus6c " ++
  "07q4gonimv369kwhld8btj5rc21ufsape " ++
  "08v75ew4tnrqho91j6kpsd2mif3cbglau " ++
  "0o9m2fcwh4ng6t7b3pj1vkaq5ruid8esl"

theorem pass_33 : radix_33.sixTest 1 0 table_33 = true := by decide +kernel

def radix_34 : Radix (Fin 33) := Radix.cyclic 33

def table_34 : String :=
  "0qw6p1ckft5-ai4u7rm8j2vohbsl3ed9gnc " ++
  "07sibw39pjn2ht1ofv4ecmq8kdgu-r5al6b " ++
  "0nirudlaebm98q6321-otgw4sfkcp7v5jhw " ++
  "0ka-dlq4co8t13hwbnufvsemigr7962jp52"

theorem pass_34 : radix_34.sixTest 1 1 table_34 = true := by decide +kernel

def radix_36 : Radix (Fin 2 × Fin 2 × Fin 3 × Fin 3) := Radix.cons 2 (Radix.cons 2 (Radix.cons 3 (Radix.cyclic 3)))

def table_36 : String :=
  "0ktlu4y8pn5c6gobj13rfva7e2zhxqsi9mdw " ++
  "0okin3q6ldfp9jgmacrwyzsuvxt4e2h5781b " ++
  "0jcp96f3muq5n2r8xkwigodtazls7h4eybv1 " ++
  "0ygxf2h1zv4o3qupw569lbn8m7ajcseritkd"

theorem pass_36 : radix_36.sixTest 1 0 table_36 = true := by decide +kernel

def radix_38 : Radix (Fin 37) := Radix.cyclic 37

def table_38 : String :=
  "g4z7xwcvjh1-li9pyof2m683n0art5skeqbduAp " ++
  "s8h6yorfwb-clq2vkmz43dAjip0gea5t1n7ux9A " ++
  "gvfeujqzd10lcAhnm2ky7iaw59-s8bo6rt4x3pA " ++
  "sywar6zcinqb0vxetkmh54gpd91-2o8lju3f7A9"

theorem pass_38 : radix_38.sixTest 1 1 table_38 = true := by decide +kernel

def radix_39 : Radix (Fin 39) := Radix.cyclic 39

def table_39 : String :=
  "0mv7uAtyencibxj41qf2BodCzk6slrgp5a39w8h " ++
  "0oCrA6eqjz8wym9l2tsngbaBiuh57v4kdpx3c1f " ++
  "06qbnz79mlCot38jBeycr5p2kvAaf1ihuw4gsdx " ++
  "07sey9nlfckCx8BdhAa4zt3mq2v61jroigu5pbw"

theorem pass_39 : radix_39.sixTest 1 0 table_39 = true := by decide +kernel

def radix_42 : Radix (Fin 35) := Radix.cyclic 35

def table_42 : String :=
  "4-m-s28glf3--iqtcy1069hn-wkejrx7-d-5abopuv18ajpry " ++
  "47hte-p5b--302r1gcnvy8x-w--oua-l6iskd9qmfj7yivh1s " ++
  "-m8f-uwa1hb9g-ts0--j76-4qoiyp35-krdnex2lcvbh5vuio " ++
  "nwyktb-i7upxc8---q9v--r42a5sh-o6f13mlgjed0827jsxr"

theorem pass_42 : radix_42.sixTest 1 7 table_42 = true := by decide +kernel

def radix_44 : Radix (Fin 2 × Fin 2 × Fin 11) := Radix.cons 2 (Radix.cons 2 (Radix.cyclic 11))

def table_44 : String :=
  "0HgatnfEc84pxhvy7e2DAsl1Gq5kCjFmrd9wi6bBuo3z " ++
  "0gE1CfGum37qw9AarHdlFh5ozkyiB4nj8pxtDs2cevb6 " ++
  "0rd6mbDHp79huwikA5sFlqzg32xafvGEBje4tny18Cco " ++
  "0Gj4iahtFyskeCquHn9wf6BxE1mz72rgovbp8c35DldA"

theorem pass_44 : radix_44.sixTest 1 0 table_44 = true := by decide +kernel

def radix_48 : Radix (Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2) := Radix.cons 3 (Radix.cons 2 (Radix.cons 2 (Radix.cons 2 (Radix.cyclic 2))))

def table_48 : String :=
  "6pbCr4A9fy2twdv0GJ3mLEk17iKFg5HIj8xqahozBuncsDel " ++
  "iwbdHp60e8nB35KsLlD1uAaIy4GgfFrxJ7qocCjhvtE2mk9z " ++
  "5DJrEakywm8GpLB7Khfguxv02tzsidjIHo34nAbce9Cl61qF " ++
  "F9leaGdmj8LfbgcIKr0zoJw36BEtC5uHqy1kxpn27isAh4Dv"

theorem pass_48 : radix_48.sixTest 1 0 table_48 = true := by decide +kernel

def radix_52 : Radix (Fin 2 × Fin 2 × Fin 13) := Radix.cons 2 (Radix.cons 2 (Radix.cyclic 13))

def table_52 : String :=
  "0yChdrlf4NqFxB6jLmkwIcpavGP3oJ5Otse2HgAK9EM18iu7bnzD " ++
  "0kFNfMPqx715LgtAr8J2p9cIG4wbBsvHDKiuanh3OmeC6lzodjyE " ++
  "0v74k2gMulioP15NDBHxCJfOdIyKrAbheGpEwzcsjq6aLm3nt8F9 " ++
  "0gPputEeoGBfbnmyj1M7FdADzHcCiOhw8JsKr594kx2NvLqaI63l"

theorem pass_52 : radix_52.sixTest 1 0 table_52 = true := by decide +kernel

end ClassicalBase

open ClassicalBase

theorem table_ic_12 : IC (Fin 4) 12 0 :=
  radix_12.six_sound 1 0 table_12 pass_12

theorem c4_12 : C (Fin 4) 12 :=
  table_ic_12.complete

theorem table_ic_14 : IC (Fin 4) 14 0 :=
  radix_14.six_sound 2 0 table_14 pass_14

theorem c4_14 : C (Fin 4) 14 :=
  table_ic_14.complete

theorem table_ic_18 : IC (Fin 4) 18 0 :=
  radix_18.six_sound 2 0 table_18 pass_18

theorem c4_18 : C (Fin 4) 18 :=
  table_ic_18.complete

theorem table_ic_20 : IC (Fin 4) 19 1 :=
  radix_20.six_sound 1 1 table_20 pass_20

theorem c4_20 : C (Fin 4) 20 :=
  fill table_ic_20 c4_1

theorem table_ic_21 : IC (Fin 4) 21 0 :=
  radix_21.six_sound 1 0 table_21 pass_21

theorem c4_21 : C (Fin 4) 21 :=
  table_ic_21.complete

theorem table_ic_24 : IC (Fin 4) 24 0 :=
  radix_24.six_sound 1 0 table_24 pass_24

theorem c4_24 : C (Fin 4) 24 :=
  table_ic_24.complete

theorem table_ic_26 : IC (Fin 4) 21 5 :=
  radix_26.six_sound 1 5 table_26 pass_26

theorem c4_26 : C (Fin 4) 26 :=
  fill table_ic_26 c4_5

theorem table_ic_28 : IC (Fin 4) 28 0 :=
  radix_28.six_sound 1 0 table_28 pass_28

theorem c4_28 : C (Fin 4) 28 :=
  table_ic_28.complete

theorem table_ic_30 : IC (Fin 4) 25 5 :=
  radix_30.six_sound 1 5 table_30 pass_30

theorem c4_30 : C (Fin 4) 30 :=
  fill table_ic_30 c4_5

theorem table_ic_33 : IC (Fin 4) 33 0 :=
  radix_33.six_sound 1 0 table_33 pass_33

theorem c4_33 : C (Fin 4) 33 :=
  table_ic_33.complete

theorem table_ic_34 : IC (Fin 4) 33 1 :=
  radix_34.six_sound 1 1 table_34 pass_34

theorem c4_34 : C (Fin 4) 34 :=
  fill table_ic_34 c4_1

theorem table_ic_36 : IC (Fin 4) 36 0 :=
  radix_36.six_sound 1 0 table_36 pass_36

theorem c4_36 : C (Fin 4) 36 :=
  table_ic_36.complete

theorem table_ic_38 : IC (Fin 4) 37 1 :=
  radix_38.six_sound 1 1 table_38 pass_38

theorem c4_38 : C (Fin 4) 38 :=
  fill table_ic_38 c4_1

theorem table_ic_39 : IC (Fin 4) 39 0 :=
  radix_39.six_sound 1 0 table_39 pass_39

theorem c4_39 : C (Fin 4) 39 :=
  table_ic_39.complete

theorem table_ic_42 : IC (Fin 4) 35 7 :=
  radix_42.six_sound 1 7 table_42 pass_42

theorem c4_42 : C (Fin 4) 42 :=
  fill table_ic_42 c4_7

theorem table_ic_44 : IC (Fin 4) 44 0 :=
  radix_44.six_sound 1 0 table_44 pass_44

theorem c4_44 : C (Fin 4) 44 :=
  table_ic_44.complete

theorem table_ic_48 : IC (Fin 4) 48 0 :=
  radix_48.six_sound 1 0 table_48 pass_48

theorem c4_48 : C (Fin 4) 48 :=
  table_ic_48.complete

theorem table_ic_52 : IC (Fin 4) 52 0 :=
  radix_52.six_sound 1 0 table_52 pass_52

theorem c4_52 : C (Fin 4) 52 :=
  table_ic_52.complete

end QuantumLatin
