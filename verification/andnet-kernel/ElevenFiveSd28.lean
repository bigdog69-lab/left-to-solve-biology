import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5040 (r : Model) : Yes (asgn r) (seeds 5040) :=
  moveClause r 5040 (sparseMask 0x300c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1582 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed5041 (r : Model) : Yes (asgn r) (seeds 5041) :=
  moveClause r 5041 (sparseMask 0xc60c59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1582 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5042 (r : Model) : Yes (asgn r) (seeds 5042) :=
  moveClause r 5042 (sparseMask 0x14f0c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1583 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed5043 (r : Model) : Yes (asgn r) (seeds 5043) :=
  moveClause r 5043 (sparseMask 0x3a0c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1583 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5044 (r : Model) : Yes (asgn r) (seeds 5044) :=
  moveClause r 5044 (sparseMask 0xca0c5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1583 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5045 (r : Model) : Yes (asgn r) (seeds 5045) :=
  moveClause r 5045 (sparseMask 0x1750c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1584 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed5046 (r : Model) : Yes (asgn r) (seeds 5046) :=
  moveClause r 5046 (sparseMask 0x440c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1584 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5047 (r : Model) : Yes (asgn r) (seeds 5047) :=
  moveClause r 5047 (sparseMask 0xce0c5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1584 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5048 (r : Model) : Yes (asgn r) (seeds 5048) :=
  moveClause r 5048 (sparseMask 0x1990c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1585 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5049 (r : Model) : Yes (asgn r) (seeds 5049) :=
  moveClause r 5049 (sparseMask 0x580c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1585 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5050 (r : Model) : Yes (asgn r) (seeds 5050) :=
  moveClause r 5050 (sparseMask 0xd60c5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1585 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5051 (r : Model) : Yes (asgn r) (seeds 5051) :=
  moveClause r 5051 (sparseMask 0x19d0c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1586 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5052 (r : Model) : Yes (asgn r) (seeds 5052) :=
  moveClause r 5052 (sparseMask 0x620c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1586 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5053 (r : Model) : Yes (asgn r) (seeds 5053) :=
  moveClause r 5053 (sparseMask 0xda0c61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1586 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5056 (r : Model) : Yes (asgn r) (seeds 5056) :=
  moveClause r 5056 (sparseMask 0x4f00e305c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 8 4 h0 h1 h2

theorem seed5058 (r : Model) : Yes (asgn r) (seeds 5058) :=
  moveClause r 5058 (sparseMask 0x1230c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1587 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed5059 (r : Model) : Yes (asgn r) (seeds 5059) :=
  moveClause r 5059 (sparseMask 0x300c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1587 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed5060 (r : Model) : Yes (asgn r) (seeds 5060) :=
  moveClause r 5060 (sparseMask 0x1000c63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1587 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5061 (r : Model) : Yes (asgn r) (seeds 5061) :=
  moveClause r 5061 (sparseMask 0x3a0c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1588 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5062 (r : Model) : Yes (asgn r) (seeds 5062) :=
  moveClause r 5062 (sparseMask 0x1040c65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1588 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5063 (r : Model) : Yes (asgn r) (seeds 5063) :=
  moveClause r 5063 (sparseMask 0x1750c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1589 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed5064 (r : Model) : Yes (asgn r) (seeds 5064) :=
  moveClause r 5064 (sparseMask 0x1080c67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1589 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5065 (r : Model) : Yes (asgn r) (seeds 5065) :=
  moveClause r 5065 (sparseMask 0x1990c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1590 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5066 (r : Model) : Yes (asgn r) (seeds 5066) :=
  moveClause r 5066 (sparseMask 0x1100c69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1590 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5067 (r : Model) : Yes (asgn r) (seeds 5067) :=
  moveClause r 5067 (sparseMask 0x19d0c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1591 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5068 (r : Model) : Yes (asgn r) (seeds 5068) :=
  moveClause r 5068 (sparseMask 0x620c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1591 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5069 (r : Model) : Yes (asgn r) (seeds 5069) :=
  moveClause r 5069 (sparseMask 0x1140c6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1591 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5073 (r : Model) : Yes (asgn r) (seeds 5073) :=
  moveClause r 5073 (sparseMask 0x14f0c6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1592 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed5074 (r : Model) : Yes (asgn r) (seeds 5074) :=
  moveClause r 5074 (sparseMask 0x1320c6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1592 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5075 (r : Model) : Yes (asgn r) (seeds 5075) :=
  moveClause r 5075 (sparseMask 0x1360c6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1593 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5076 (r : Model) : Yes (asgn r) (seeds 5076) :=
  moveClause r 5076 (sparseMask 0x580c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1594 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5077 (r : Model) : Yes (asgn r) (seeds 5077) :=
  moveClause r 5077 (sparseMask 0x13e0c71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1594 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5078 (r : Model) : Yes (asgn r) (seeds 5078) :=
  moveClause r 5078 (sparseMask 0x620c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1595 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5079 (r : Model) : Yes (asgn r) (seeds 5079) :=
  moveClause r 5079 (sparseMask 0x1420c73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1595 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5082 (r : Model) : Yes (asgn r) (seeds 5082) :=
  moveClause r 5082 (sparseMask 0x4f01470783) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 8 6 h0 h1 h2

theorem seed5084 (r : Model) : Yes (asgn r) (seeds 5084) :=
  moveClause r 5084 (sparseMask 0x1750c75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1596 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed5085 (r : Model) : Yes (asgn r) (seeds 5085) :=
  moveClause r 5085 (sparseMask 0x15e0c75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1596 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5086 (r : Model) : Yes (asgn r) (seeds 5086) :=
  moveClause r 5086 (sparseMask 0x1990c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1597 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5087 (r : Model) : Yes (asgn r) (seeds 5087) :=
  moveClause r 5087 (sparseMask 0x1660c77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1597 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5088 (r : Model) : Yes (asgn r) (seeds 5088) :=
  moveClause r 5088 (sparseMask 0x19d0c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1598 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5089 (r : Model) : Yes (asgn r) (seeds 5089) :=
  moveClause r 5089 (sparseMask 0x620c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1598 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5090 (r : Model) : Yes (asgn r) (seeds 5090) :=
  moveClause r 5090 (sparseMask 0x16a0c79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1598 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5094 (r : Model) : Yes (asgn r) (seeds 5094) :=
  moveClause r 5094 (sparseMask 0x1990c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1599 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5095 (r : Model) : Yes (asgn r) (seeds 5095) :=
  moveClause r 5095 (sparseMask 0x580c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1599 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed5096 (r : Model) : Yes (asgn r) (seeds 5096) :=
  moveClause r 5096 (sparseMask 0x1880c7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1599 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5097 (r : Model) : Yes (asgn r) (seeds 5097) :=
  moveClause r 5097 (sparseMask 0x19d0c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1600 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5098 (r : Model) : Yes (asgn r) (seeds 5098) :=
  moveClause r 5098 (sparseMask 0x620c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1600 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5099 (r : Model) : Yes (asgn r) (seeds 5099) :=
  moveClause r 5099 (sparseMask 0x18c0c7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1600 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5102 (r : Model) : Yes (asgn r) (seeds 5102) :=
  moveClause r 5102 (sparseMask 0x4f01ad0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 8 9 h0 h1 h2

theorem seed5104 (r : Model) : Yes (asgn r) (seeds 5104) :=
  moveClause r 5104 (sparseMask 0x19d0c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1601 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed5105 (r : Model) : Yes (asgn r) (seeds 5105) :=
  moveClause r 5105 (sparseMask 0x1be0c7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1601 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5107 (r : Model) : Yes (asgn r) (seeds 5107) :=
  moveClause r 5107 (sparseMask 0x8f6096e0c82) (by decide +kernel) fun h =>
  let h0 := pos h (eq1602 r) rfl
  let h1 := pos h (eq1208 r) rfl
  let h2 := pos h (eq1148 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5112 (r : Model) : Yes (asgn r) (seeds 5112) :=
  moveClause r 5112 (sparseMask 0x5005902c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.triangle 0 9 1 h0 h1 h2

theorem seed5114 (r : Model) : Yes (asgn r) (seeds 5114) :=
  moveClause r 5114 (sparseMask 0x2e0c83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1603 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed5115 (r : Model) : Yes (asgn r) (seeds 5115) :=
  moveClause r 5115 (sparseMask 0x380c85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1604 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed5116 (r : Model) : Yes (asgn r) (seeds 5116) :=
  moveClause r 5116 (sparseMask 0x420c87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1605 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed5117 (r : Model) : Yes (asgn r) (seeds 5117) :=
  moveClause r 5117 (sparseMask 0x4c0c89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1606 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed5118 (r : Model) : Yes (asgn r) (seeds 5118) :=
  moveClause r 5118 (sparseMask 0x600c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1607 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed5119 (r : Model) : Yes (asgn r) (seeds 5119) :=
  moveClause r 5119 (sparseMask 0x620c8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1607 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed5121 (r : Model) : Yes (asgn r) (seeds 5121) :=
  moveClause r 5121 (sparseMask 0x1ad0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1608 r) rfl
  let h1 := neg h (eq216 r) rfl
  h0.1 h1

theorem seed5122 (r : Model) : Yes (asgn r) (seeds 5122) :=
  moveClause r 5122 (sparseMask 0x580c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1608 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed5123 (r : Model) : Yes (asgn r) (seeds 5123) :=
  moveClause r 5123 (sparseMask 0x5701ae0c8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1608 r) rfl
  let h1 := pos h (eq216 r) rfl
  let h2 := neg h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5125 (r : Model) : Yes (asgn r) (seeds 5125) :=
  moveClause r 5125 (sparseMask 0x59006f03d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.triangle 0 9 2 h0 h1 h2

theorem seed5127 (r : Model) : Yes (asgn r) (seeds 5127) :=
  moveClause r 5127 (sparseMask 0x8c0c8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1609 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5128 (r : Model) : Yes (asgn r) (seeds 5128) :=
  moveClause r 5128 (sparseMask 0x3a0c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1610 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5129 (r : Model) : Yes (asgn r) (seeds 5129) :=
  moveClause r 5129 (sparseMask 0x900c91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1610 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5130 (r : Model) : Yes (asgn r) (seeds 5130) :=
  moveClause r 5130 (sparseMask 0x1790c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1611 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed5131 (r : Model) : Yes (asgn r) (seeds 5131) :=
  moveClause r 5131 (sparseMask 0x440c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1611 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5132 (r : Model) : Yes (asgn r) (seeds 5132) :=
  moveClause r 5132 (sparseMask 0x940c93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1611 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5133 (r : Model) : Yes (asgn r) (seeds 5133) :=
  moveClause r 5133 (sparseMask 0x1990c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1612 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5134 (r : Model) : Yes (asgn r) (seeds 5134) :=
  moveClause r 5134 (sparseMask 0x4e0c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1612 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5135 (r : Model) : Yes (asgn r) (seeds 5135) :=
  moveClause r 5135 (sparseMask 0x980c95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1612 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5136 (r : Model) : Yes (asgn r) (seeds 5136) :=
  moveClause r 5136 (sparseMask 0x620c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1613 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5137 (r : Model) : Yes (asgn r) (seeds 5137) :=
  moveClause r 5137 (sparseMask 0xa00c97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1613 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5141 (r : Model) : Yes (asgn r) (seeds 5141) :=
  moveClause r 5141 (sparseMask 0xc60c99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1614 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5142 (r : Model) : Yes (asgn r) (seeds 5142) :=
  moveClause r 5142 (sparseMask 0x1530c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1615 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed5143 (r : Model) : Yes (asgn r) (seeds 5143) :=
  moveClause r 5143 (sparseMask 0xca0c9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1615 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5144 (r : Model) : Yes (asgn r) (seeds 5144) :=
  moveClause r 5144 (sparseMask 0x440c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1616 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5145 (r : Model) : Yes (asgn r) (seeds 5145) :=
  moveClause r 5145 (sparseMask 0xce0c9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1616 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5146 (r : Model) : Yes (asgn r) (seeds 5146) :=
  moveClause r 5146 (sparseMask 0x1990c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1617 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5147 (r : Model) : Yes (asgn r) (seeds 5147) :=
  moveClause r 5147 (sparseMask 0x4e0c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1617 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5148 (r : Model) : Yes (asgn r) (seeds 5148) :=
  moveClause r 5148 (sparseMask 0xd20c9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1617 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5149 (r : Model) : Yes (asgn r) (seeds 5149) :=
  moveClause r 5149 (sparseMask 0x620ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1618 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5150 (r : Model) : Yes (asgn r) (seeds 5150) :=
  moveClause r 5150 (sparseMask 0xda0ca1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1618 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5153 (r : Model) : Yes (asgn r) (seeds 5153) :=
  moveClause r 5153 (sparseMask 0x5900e305dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 9 4 h0 h1 h2

theorem seed5155 (r : Model) : Yes (asgn r) (seeds 5155) :=
  moveClause r 5155 (sparseMask 0x1270ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1619 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed5156 (r : Model) : Yes (asgn r) (seeds 5156) :=
  moveClause r 5156 (sparseMask 0x300ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1619 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed5157 (r : Model) : Yes (asgn r) (seeds 5157) :=
  moveClause r 5157 (sparseMask 0x1000ca3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1619 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5158 (r : Model) : Yes (asgn r) (seeds 5158) :=
  moveClause r 5158 (sparseMask 0x1530ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1620 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed5159 (r : Model) : Yes (asgn r) (seeds 5159) :=
  moveClause r 5159 (sparseMask 0x3a0ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1620 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed5160 (r : Model) : Yes (asgn r) (seeds 5160) :=
  moveClause r 5160 (sparseMask 0x1040ca5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1620 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed5161 (r : Model) : Yes (asgn r) (seeds 5161) :=
  moveClause r 5161 (sparseMask 0x1790ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1621 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed5162 (r : Model) : Yes (asgn r) (seeds 5162) :=
  moveClause r 5162 (sparseMask 0x440ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1621 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5163 (r : Model) : Yes (asgn r) (seeds 5163) :=
  moveClause r 5163 (sparseMask 0x1080ca7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1621 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5164 (r : Model) : Yes (asgn r) (seeds 5164) :=
  moveClause r 5164 (sparseMask 0x1990ca9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1622 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5165 (r : Model) : Yes (asgn r) (seeds 5165) :=
  moveClause r 5165 (sparseMask 0x4e0ca9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1622 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5166 (r : Model) : Yes (asgn r) (seeds 5166) :=
  moveClause r 5166 (sparseMask 0x10c0ca9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1622 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5167 (r : Model) : Yes (asgn r) (seeds 5167) :=
  moveClause r 5167 (sparseMask 0x1b70cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1623 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5168 (r : Model) : Yes (asgn r) (seeds 5168) :=
  moveClause r 5168 (sparseMask 0x620cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1623 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5169 (r : Model) : Yes (asgn r) (seeds 5169) :=
  moveClause r 5169 (sparseMask 0x1140cab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1623 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5173 (r : Model) : Yes (asgn r) (seeds 5173) :=
  moveClause r 5173 (sparseMask 0x1530cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1624 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed5174 (r : Model) : Yes (asgn r) (seeds 5174) :=
  moveClause r 5174 (sparseMask 0x1320cad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1624 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed5175 (r : Model) : Yes (asgn r) (seeds 5175) :=
  moveClause r 5175 (sparseMask 0x1360caf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1625 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5176 (r : Model) : Yes (asgn r) (seeds 5176) :=
  moveClause r 5176 (sparseMask 0x4e0cb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1626 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5177 (r : Model) : Yes (asgn r) (seeds 5177) :=
  moveClause r 5177 (sparseMask 0x13a0cb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1626 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed5178 (r : Model) : Yes (asgn r) (seeds 5178) :=
  moveClause r 5178 (sparseMask 0x1420cb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1627 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5182 (r : Model) : Yes (asgn r) (seeds 5182) :=
  moveClause r 5182 (sparseMask 0x1790cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1628 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed5183 (r : Model) : Yes (asgn r) (seeds 5183) :=
  moveClause r 5183 (sparseMask 0x440cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1628 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed5184 (r : Model) : Yes (asgn r) (seeds 5184) :=
  moveClause r 5184 (sparseMask 0x15e0cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1628 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5185 (r : Model) : Yes (asgn r) (seeds 5185) :=
  moveClause r 5185 (sparseMask 0x1990cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1629 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5186 (r : Model) : Yes (asgn r) (seeds 5186) :=
  moveClause r 5186 (sparseMask 0x4e0cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1629 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed5187 (r : Model) : Yes (asgn r) (seeds 5187) :=
  moveClause r 5187 (sparseMask 0x1620cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1629 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5188 (r : Model) : Yes (asgn r) (seeds 5188) :=
  moveClause r 5188 (sparseMask 0x620cb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1630 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5189 (r : Model) : Yes (asgn r) (seeds 5189) :=
  moveClause r 5189 (sparseMask 0x16a0cb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1630 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5193 (r : Model) : Yes (asgn r) (seeds 5193) :=
  moveClause r 5193 (sparseMask 0x1990cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1631 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed5194 (r : Model) : Yes (asgn r) (seeds 5194) :=
  moveClause r 5194 (sparseMask 0x1840cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1631 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5195 (r : Model) : Yes (asgn r) (seeds 5195) :=
  moveClause r 5195 (sparseMask 0x1b70cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1632 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5196 (r : Model) : Yes (asgn r) (seeds 5196) :=
  moveClause r 5196 (sparseMask 0x620cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1632 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5197 (r : Model) : Yes (asgn r) (seeds 5197) :=
  moveClause r 5197 (sparseMask 0x18c0cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1632 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5200 (r : Model) : Yes (asgn r) (seeds 5200) :=
  moveClause r 5200 (sparseMask 0x59019108f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 9 8 h0 h1 h2

theorem seed5202 (r : Model) : Yes (asgn r) (seeds 5202) :=
  moveClause r 5202 (sparseMask 0x1b70cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1633 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed5203 (r : Model) : Yes (asgn r) (seeds 5203) :=
  moveClause r 5203 (sparseMask 0x620cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1633 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed5204 (r : Model) : Yes (asgn r) (seeds 5204) :=
  moveClause r 5204 (sparseMask 0x1a80cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1633 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed5207 (r : Model) : Yes (asgn r) (seeds 5207) :=
  moveClause r 5207 (sparseMask 0x5901c1090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq46 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq226 r) rfl
  r.q.triangle 0 9 10 h0 h1 h2

theorem seed5211 (r : Model) : Yes (asgn r) (seeds 5211) :=
  moveClause r 5211 (sparseMask 0x2e0cc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1634 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed5212 (r : Model) : Yes (asgn r) (seeds 5212) :=
  moveClause r 5212 (sparseMask 0x380cc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1635 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed5213 (r : Model) : Yes (asgn r) (seeds 5213) :=
  moveClause r 5213 (sparseMask 0x420cc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1636 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed5214 (r : Model) : Yes (asgn r) (seeds 5214) :=
  moveClause r 5214 (sparseMask 0x4c0cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1637 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed5215 (r : Model) : Yes (asgn r) (seeds 5215) :=
  moveClause r 5215 (sparseMask 0x560cc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1638 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed5216 (r : Model) : Yes (asgn r) (seeds 5216) :=
  moveClause r 5216 (sparseMask 0x580cc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1638 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed5218 (r : Model) : Yes (asgn r) (seeds 5218) :=
  moveClause r 5218 (sparseMask 0x1c10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1639 r) rfl
  let h1 := neg h (eq226 r) rfl
  h0.1 h1

theorem seed5219 (r : Model) : Yes (asgn r) (seeds 5219) :=
  moveClause r 5219 (sparseMask 0x620ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1639 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2

end ElevenFiveSAT
