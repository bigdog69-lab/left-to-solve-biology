import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21060 (r : Model) : Yes (asgn r) (seeds 21060) :=
  moveClause r 21060 (sparseMask 0x51b2dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6149 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.1 h1

theorem seed21061 (r : Model) : Yes (asgn r) (seeds 21061) :=
  moveClause r 21061 (sparseMask 0x5152dd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6149 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed21062 (r : Model) : Yes (asgn r) (seeds 21062) :=
  moveClause r 21062 (sparseMask 0x516051c2dd62dd8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6149 r) rfl
  let h1 := pos h (eq6148 r) rfl
  let h2 := pos h (eq655 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21063 (r : Model) : Yes (asgn r) (seeds 21063) :=
  moveClause r 21063 (sparseMask 0x1232dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6150 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed21064 (r : Model) : Yes (asgn r) (seeds 21064) :=
  moveClause r 21064 (sparseMask 0x11f2dd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6150 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.2 h1

theorem seed21065 (r : Model) : Yes (asgn r) (seeds 21065) :=
  moveClause r 21065 (sparseMask 0x12001242dda) (by decide +kernel) fun h =>
  let h0 := pos h (eq6150 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21066 (r : Model) : Yes (asgn r) (seeds 21066) :=
  moveClause r 21066 (sparseMask 0x2dd92ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6151 r) rfl
  let h1 := neg h (eq6150 r) rfl
  h0.1 h1

theorem seed21067 (r : Model) : Yes (asgn r) (seeds 21067) :=
  moveClause r 21067 (sparseMask 0x6152ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6151 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.1 h1

theorem seed21068 (r : Model) : Yes (asgn r) (seeds 21068) :=
  moveClause r 21068 (sparseMask 0x60f2ddb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6151 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed21069 (r : Model) : Yes (asgn r) (seeds 21069) :=
  moveClause r 21069 (sparseMask 0x61006162dda2ddc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6151 r) rfl
  let h1 := pos h (eq6150 r) rfl
  let h2 := pos h (eq780 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21070 (r : Model) : Yes (asgn r) (seeds 21070) :=
  moveClause r 21070 (sparseMask 0x14f2ddd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6152 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed21071 (r : Model) : Yes (asgn r) (seeds 21071) :=
  moveClause r 21071 (sparseMask 0x14b2ddd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6152 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.2 h1

theorem seed21072 (r : Model) : Yes (asgn r) (seeds 21072) :=
  moveClause r 21072 (sparseMask 0x14c01502dde) (by decide +kernel) fun h =>
  let h0 := pos h (eq6152 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21073 (r : Model) : Yes (asgn r) (seeds 21073) :=
  moveClause r 21073 (sparseMask 0x2ddd2ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6153 r) rfl
  let h1 := neg h (eq6152 r) rfl
  h0.1 h1

theorem seed21074 (r : Model) : Yes (asgn r) (seeds 21074) :=
  moveClause r 21074 (sparseMask 0x6f32ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6153 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.1 h1

theorem seed21075 (r : Model) : Yes (asgn r) (seeds 21075) :=
  moveClause r 21075 (sparseMask 0x6ed2ddf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6153 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed21076 (r : Model) : Yes (asgn r) (seeds 21076) :=
  moveClause r 21076 (sparseMask 0x6ee06f42dde2de0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6153 r) rfl
  let h1 := pos h (eq6152 r) rfl
  let h2 := pos h (eq891 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21077 (r : Model) : Yes (asgn r) (seeds 21077) :=
  moveClause r 21077 (sparseMask 0x1992de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6154 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed21078 (r : Model) : Yes (asgn r) (seeds 21078) :=
  moveClause r 21078 (sparseMask 0x1792de1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6154 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.2 h1

theorem seed21079 (r : Model) : Yes (asgn r) (seeds 21079) :=
  moveClause r 21079 (sparseMask 0x17a019a2de2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6154 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21080 (r : Model) : Yes (asgn r) (seeds 21080) :=
  moveClause r 21080 (sparseMask 0x2de12de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6155 r) rfl
  let h1 := neg h (eq6154 r) rfl
  h0.1 h1

theorem seed21081 (r : Model) : Yes (asgn r) (seeds 21081) :=
  moveClause r 21081 (sparseMask 0x9092de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6155 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.1 h1

theorem seed21082 (r : Model) : Yes (asgn r) (seeds 21082) :=
  moveClause r 21082 (sparseMask 0x9052de3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6155 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed21083 (r : Model) : Yes (asgn r) (seeds 21083) :=
  moveClause r 21083 (sparseMask 0x906090a2de22de4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6155 r) rfl
  let h1 := pos h (eq6154 r) rfl
  let h2 := pos h (eq1158 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21084 (r : Model) : Yes (asgn r) (seeds 21084) :=
  moveClause r 21084 (sparseMask 0x19d2de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6156 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed21085 (r : Model) : Yes (asgn r) (seeds 21085) :=
  moveClause r 21085 (sparseMask 0x17d2de5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6156 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.2 h1

theorem seed21086 (r : Model) : Yes (asgn r) (seeds 21086) :=
  moveClause r 21086 (sparseMask 0x17e019e2de6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6156 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21087 (r : Model) : Yes (asgn r) (seeds 21087) :=
  moveClause r 21087 (sparseMask 0x2de52de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6157 r) rfl
  let h1 := neg h (eq6156 r) rfl
  h0.1 h1

theorem seed21088 (r : Model) : Yes (asgn r) (seeds 21088) :=
  moveClause r 21088 (sparseMask 0x97d2de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6157 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.1 h1

theorem seed21089 (r : Model) : Yes (asgn r) (seeds 21089) :=
  moveClause r 21089 (sparseMask 0x9792de7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6157 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed21090 (r : Model) : Yes (asgn r) (seeds 21090) :=
  moveClause r 21090 (sparseMask 0x97a097e2de62de8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6157 r) rfl
  let h1 := pos h (eq6156 r) rfl
  let h2 := pos h (eq1216 r) rfl
  let h3 := pos h (eq1214 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21092 (r : Model) : Yes (asgn r) (seeds 21092) :=
  moveClause r 21092 (sparseMask 0x572de9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6158 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed21093 (r : Model) : Yes (asgn r) (seeds 21093) :=
  moveClause r 21093 (sparseMask 0x4400582dea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6158 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21094 (r : Model) : Yes (asgn r) (seeds 21094) :=
  moveClause r 21094 (sparseMask 0x2de92deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6159 r) rfl
  let h1 := neg h (eq6158 r) rfl
  h0.1 h1

theorem seed21095 (r : Model) : Yes (asgn r) (seeds 21095) :=
  moveClause r 21095 (sparseMask 0x5b2deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6159 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.1 h1

theorem seed21096 (r : Model) : Yes (asgn r) (seeds 21096) :=
  moveClause r 21096 (sparseMask 0x472deb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6159 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed21097 (r : Model) : Yes (asgn r) (seeds 21097) :=
  moveClause r 21097 (sparseMask 0x212ded) (by decide +kernel) fun h =>
  let h0 := neg h (eq6160 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed21098 (r : Model) : Yes (asgn r) (seeds 21098) :=
  moveClause r 21098 (sparseMask 0x1600222dee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6160 r) rfl
  let h1 := pos h (eq18 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21099 (r : Model) : Yes (asgn r) (seeds 21099) :=
  moveClause r 21099 (sparseMask 0x2ded2def) (by decide +kernel) fun h =>
  let h0 := neg h (eq6161 r) rfl
  let h1 := neg h (eq6160 r) rfl
  h0.1 h1

theorem seed21100 (r : Model) : Yes (asgn r) (seeds 21100) :=
  moveClause r 21100 (sparseMask 0x1f72def) (by decide +kernel) fun h =>
  let h0 := neg h (eq6161 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.1 h1

theorem seed21101 (r : Model) : Yes (asgn r) (seeds 21101) :=
  moveClause r 21101 (sparseMask 0x1eb2def) (by decide +kernel) fun h =>
  let h0 := neg h (eq6161 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed21102 (r : Model) : Yes (asgn r) (seeds 21102) :=
  moveClause r 21102 (sparseMask 0x1ec01f82dee2df0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6161 r) rfl
  let h1 := pos h (eq6160 r) rfl
  let h2 := pos h (eq253 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21103 (r : Model) : Yes (asgn r) (seeds 21103) :=
  moveClause r 21103 (sparseMask 0x812df1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6162 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed21104 (r : Model) : Yes (asgn r) (seeds 21104) :=
  moveClause r 21104 (sparseMask 0x7a00822df2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6162 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21105 (r : Model) : Yes (asgn r) (seeds 21105) :=
  moveClause r 21105 (sparseMask 0x2df12df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6163 r) rfl
  let h1 := neg h (eq6162 r) rfl
  h0.1 h1

theorem seed21106 (r : Model) : Yes (asgn r) (seeds 21106) :=
  moveClause r 21106 (sparseMask 0x30b2df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6163 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.1 h1

theorem seed21107 (r : Model) : Yes (asgn r) (seeds 21107) :=
  moveClause r 21107 (sparseMask 0x2ff2df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6163 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed21108 (r : Model) : Yes (asgn r) (seeds 21108) :=
  moveClause r 21108 (sparseMask 0x300030c2df22df4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6163 r) rfl
  let h1 := pos h (eq6162 r) rfl
  let h2 := pos h (eq391 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21109 (r : Model) : Yes (asgn r) (seeds 21109) :=
  moveClause r 21109 (sparseMask 0xb400bc2df6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6164 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21110 (r : Model) : Yes (asgn r) (seeds 21110) :=
  moveClause r 21110 (sparseMask 0x2df52df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6165 r) rfl
  let h1 := neg h (eq6164 r) rfl
  h0.1 h1

theorem seed21111 (r : Model) : Yes (asgn r) (seeds 21111) :=
  moveClause r 21111 (sparseMask 0x4192df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6165 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.1 h1

theorem seed21112 (r : Model) : Yes (asgn r) (seeds 21112) :=
  moveClause r 21112 (sparseMask 0x40d2df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6165 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed21113 (r : Model) : Yes (asgn r) (seeds 21113) :=
  moveClause r 21113 (sparseMask 0xf52df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6166 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed21114 (r : Model) : Yes (asgn r) (seeds 21114) :=
  moveClause r 21114 (sparseMask 0xed2df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6166 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed21115 (r : Model) : Yes (asgn r) (seeds 21115) :=
  moveClause r 21115 (sparseMask 0xee00f62dfa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6166 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21116 (r : Model) : Yes (asgn r) (seeds 21116) :=
  moveClause r 21116 (sparseMask 0x2df92dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6167 r) rfl
  let h1 := neg h (eq6166 r) rfl
  h0.1 h1

theorem seed21117 (r : Model) : Yes (asgn r) (seeds 21117) :=
  moveClause r 21117 (sparseMask 0x5212dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6167 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.1 h1

theorem seed21118 (r : Model) : Yes (asgn r) (seeds 21118) :=
  moveClause r 21118 (sparseMask 0x5152dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6167 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed21119 (r : Model) : Yes (asgn r) (seeds 21119) :=
  moveClause r 21119 (sparseMask 0x51605222dfa2dfc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6167 r) rfl
  let h1 := pos h (eq6166 r) rfl
  let h2 := pos h (eq658 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21120 (r : Model) : Yes (asgn r) (seeds 21120) :=
  moveClause r 21120 (sparseMask 0x12001282dfe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6168 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21121 (r : Model) : Yes (asgn r) (seeds 21121) :=
  moveClause r 21121 (sparseMask 0x2dfd2dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6169 r) rfl
  let h1 := neg h (eq6168 r) rfl
  h0.1 h1

theorem seed21122 (r : Model) : Yes (asgn r) (seeds 21122) :=
  moveClause r 21122 (sparseMask 0x61b2dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6169 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.1 h1

theorem seed21123 (r : Model) : Yes (asgn r) (seeds 21123) :=
  moveClause r 21123 (sparseMask 0x60f2dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6169 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed21124 (r : Model) : Yes (asgn r) (seeds 21124) :=
  moveClause r 21124 (sparseMask 0x14c01542e02) (by decide +kernel) fun h =>
  let h0 := pos h (eq6170 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21125 (r : Model) : Yes (asgn r) (seeds 21125) :=
  moveClause r 21125 (sparseMask 0x2e012e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6171 r) rfl
  let h1 := neg h (eq6170 r) rfl
  h0.1 h1

theorem seed21126 (r : Model) : Yes (asgn r) (seeds 21126) :=
  moveClause r 21126 (sparseMask 0x6f92e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6171 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.1 h1

theorem seed21127 (r : Model) : Yes (asgn r) (seeds 21127) :=
  moveClause r 21127 (sparseMask 0x6ed2e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6171 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed21128 (r : Model) : Yes (asgn r) (seeds 21128) :=
  moveClause r 21128 (sparseMask 0x176019a2e06) (by decide +kernel) fun h =>
  let h0 := pos h (eq6172 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21129 (r : Model) : Yes (asgn r) (seeds 21129) :=
  moveClause r 21129 (sparseMask 0x2e052e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6173 r) rfl
  let h1 := neg h (eq6172 r) rfl
  h0.1 h1

theorem seed21130 (r : Model) : Yes (asgn r) (seeds 21130) :=
  moveClause r 21130 (sparseMask 0x8732e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6173 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.1 h1

theorem seed21131 (r : Model) : Yes (asgn r) (seeds 21131) :=
  moveClause r 21131 (sparseMask 0x86d2e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6173 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed21132 (r : Model) : Yes (asgn r) (seeds 21132) :=
  moveClause r 21132 (sparseMask 0x17e01b82e0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6174 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21133 (r : Model) : Yes (asgn r) (seeds 21133) :=
  moveClause r 21133 (sparseMask 0x2e092e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6175 r) rfl
  let h1 := neg h (eq6174 r) rfl
  h0.1 h1

theorem seed21134 (r : Model) : Yes (asgn r) (seeds 21134) :=
  moveClause r 21134 (sparseMask 0x9812e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6175 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.1 h1

theorem seed21135 (r : Model) : Yes (asgn r) (seeds 21135) :=
  moveClause r 21135 (sparseMask 0x9792e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6175 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed21137 (r : Model) : Yes (asgn r) (seeds 21137) :=
  moveClause r 21137 (sparseMask 0x432e0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6176 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed21138 (r : Model) : Yes (asgn r) (seeds 21138) :=
  moveClause r 21138 (sparseMask 0x4400622e0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6176 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21139 (r : Model) : Yes (asgn r) (seeds 21139) :=
  moveClause r 21139 (sparseMask 0x2e0d2e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6177 r) rfl
  let h1 := neg h (eq6176 r) rfl
  h0.1 h1

theorem seed21140 (r : Model) : Yes (asgn r) (seeds 21140) :=
  moveClause r 21140 (sparseMask 0x652e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6177 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.1 h1

theorem seed21141 (r : Model) : Yes (asgn r) (seeds 21141) :=
  moveClause r 21141 (sparseMask 0x472e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6177 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed21142 (r : Model) : Yes (asgn r) (seeds 21142) :=
  moveClause r 21142 (sparseMask 0x4800662e0e2e10) (by decide +kernel) fun h =>
  let h0 := pos h (eq6177 r) rfl
  let h1 := pos h (eq6176 r) rfl
  let h2 := pos h (eq52 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21143 (r : Model) : Yes (asgn r) (seeds 21143) :=
  moveClause r 21143 (sparseMask 0x272e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6178 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed21144 (r : Model) : Yes (asgn r) (seeds 21144) :=
  moveClause r 21144 (sparseMask 0x152e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6178 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed21145 (r : Model) : Yes (asgn r) (seeds 21145) :=
  moveClause r 21145 (sparseMask 0x1600282e12) (by decide +kernel) fun h =>
  let h0 := pos h (eq6178 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21146 (r : Model) : Yes (asgn r) (seeds 21146) :=
  moveClause r 21146 (sparseMask 0x2e112e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6179 r) rfl
  let h1 := neg h (eq6178 r) rfl
  h0.1 h1

theorem seed21147 (r : Model) : Yes (asgn r) (seeds 21147) :=
  moveClause r 21147 (sparseMask 0x1fd2e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6179 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.1 h1

theorem seed21148 (r : Model) : Yes (asgn r) (seeds 21148) :=
  moveClause r 21148 (sparseMask 0x1eb2e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6179 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed21149 (r : Model) : Yes (asgn r) (seeds 21149) :=
  moveClause r 21149 (sparseMask 0x7a00862e16) (by decide +kernel) fun h =>
  let h0 := pos h (eq6180 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21150 (r : Model) : Yes (asgn r) (seeds 21150) :=
  moveClause r 21150 (sparseMask 0x2e152e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6181 r) rfl
  let h1 := neg h (eq6180 r) rfl
  h0.1 h1

theorem seed21151 (r : Model) : Yes (asgn r) (seeds 21151) :=
  moveClause r 21151 (sparseMask 0x3112e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6181 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.1 h1

theorem seed21152 (r : Model) : Yes (asgn r) (seeds 21152) :=
  moveClause r 21152 (sparseMask 0x2ff2e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6181 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed21153 (r : Model) : Yes (asgn r) (seeds 21153) :=
  moveClause r 21153 (sparseMask 0xbf2e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq6182 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed21154 (r : Model) : Yes (asgn r) (seeds 21154) :=
  moveClause r 21154 (sparseMask 0xb400c02e1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6182 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21155 (r : Model) : Yes (asgn r) (seeds 21155) :=
  moveClause r 21155 (sparseMask 0x2e192e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6183 r) rfl
  let h1 := neg h (eq6182 r) rfl
  h0.1 h1

theorem seed21156 (r : Model) : Yes (asgn r) (seeds 21156) :=
  moveClause r 21156 (sparseMask 0x41f2e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6183 r) rfl
  let h1 := neg h (eq529 r) rfl
  h0.2.1 h1

theorem seed21157 (r : Model) : Yes (asgn r) (seeds 21157) :=
  moveClause r 21157 (sparseMask 0x40d2e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6183 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed21158 (r : Model) : Yes (asgn r) (seeds 21158) :=
  moveClause r 21158 (sparseMask 0x40e04202e1a2e1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6183 r) rfl
  let h1 := pos h (eq6182 r) rfl
  let h2 := pos h (eq529 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21159 (r : Model) : Yes (asgn r) (seeds 21159) :=
  moveClause r 21159 (sparseMask 0xf92e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6184 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed21160 (r : Model) : Yes (asgn r) (seeds 21160) :=
  moveClause r 21160 (sparseMask 0xed2e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6184 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed21161 (r : Model) : Yes (asgn r) (seeds 21161) :=
  moveClause r 21161 (sparseMask 0xee00fa2e1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6184 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21162 (r : Model) : Yes (asgn r) (seeds 21162) :=
  moveClause r 21162 (sparseMask 0x2e1d2e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6185 r) rfl
  let h1 := neg h (eq6184 r) rfl
  h0.1 h1

theorem seed21163 (r : Model) : Yes (asgn r) (seeds 21163) :=
  moveClause r 21163 (sparseMask 0x5272e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6185 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.1 h1

theorem seed21164 (r : Model) : Yes (asgn r) (seeds 21164) :=
  moveClause r 21164 (sparseMask 0x5152e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6185 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed21165 (r : Model) : Yes (asgn r) (seeds 21165) :=
  moveClause r 21165 (sparseMask 0x51605282e1e2e20) (by decide +kernel) fun h =>
  let h0 := pos h (eq6185 r) rfl
  let h1 := pos h (eq6184 r) rfl
  let h2 := pos h (eq661 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21166 (r : Model) : Yes (asgn r) (seeds 21166) :=
  moveClause r 21166 (sparseMask 0x11f2e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq6186 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.2 h1

theorem seed21167 (r : Model) : Yes (asgn r) (seeds 21167) :=
  moveClause r 21167 (sparseMask 0x120012c2e22) (by decide +kernel) fun h =>
  let h0 := pos h (eq6186 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21168 (r : Model) : Yes (asgn r) (seeds 21168) :=
  moveClause r 21168 (sparseMask 0x2e212e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6187 r) rfl
  let h1 := neg h (eq6186 r) rfl
  h0.1 h1

theorem seed21169 (r : Model) : Yes (asgn r) (seeds 21169) :=
  moveClause r 21169 (sparseMask 0x6212e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6187 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.1 h1

theorem seed21170 (r : Model) : Yes (asgn r) (seeds 21170) :=
  moveClause r 21170 (sparseMask 0x60f2e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6187 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed21171 (r : Model) : Yes (asgn r) (seeds 21171) :=
  moveClause r 21171 (sparseMask 0x61006222e222e24) (by decide +kernel) fun h =>
  let h0 := pos h (eq6187 r) rfl
  let h1 := pos h (eq6186 r) rfl
  let h2 := pos h (eq786 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21172 (r : Model) : Yes (asgn r) (seeds 21172) :=
  moveClause r 21172 (sparseMask 0x14c01582e26) (by decide +kernel) fun h =>
  let h0 := pos h (eq6188 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21173 (r : Model) : Yes (asgn r) (seeds 21173) :=
  moveClause r 21173 (sparseMask 0x2e252e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6189 r) rfl
  let h1 := neg h (eq6188 r) rfl
  h0.1 h1

theorem seed21174 (r : Model) : Yes (asgn r) (seeds 21174) :=
  moveClause r 21174 (sparseMask 0x6ff2e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6189 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.1 h1

theorem seed21175 (r : Model) : Yes (asgn r) (seeds 21175) :=
  moveClause r 21175 (sparseMask 0x6ed2e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6189 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed21176 (r : Model) : Yes (asgn r) (seeds 21176) :=
  moveClause r 21176 (sparseMask 0x19d2e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq6190 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed21177 (r : Model) : Yes (asgn r) (seeds 21177) :=
  moveClause r 21177 (sparseMask 0x1752e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq6190 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.2 h1

theorem seed21178 (r : Model) : Yes (asgn r) (seeds 21178) :=
  moveClause r 21178 (sparseMask 0x176019e2e2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6190 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21179 (r : Model) : Yes (asgn r) (seeds 21179) :=
  moveClause r 21179 (sparseMask 0x2e292e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6191 r) rfl
  let h1 := neg h (eq6190 r) rfl
  h0.1 h1

theorem seed21180 (r : Model) : Yes (asgn r) (seeds 21180) :=
  moveClause r 21180 (sparseMask 0x8792e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6191 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.1 h1

theorem seed21181 (r : Model) : Yes (asgn r) (seeds 21181) :=
  moveClause r 21181 (sparseMask 0x86d2e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6191 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed21182 (r : Model) : Yes (asgn r) (seeds 21182) :=
  moveClause r 21182 (sparseMask 0x86e087a2e2a2e2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6191 r) rfl
  let h1 := pos h (eq6190 r) rfl
  let h2 := pos h (eq1086 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21183 (r : Model) : Yes (asgn r) (seeds 21183) :=
  moveClause r 21183 (sparseMask 0x1b72e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6192 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed21184 (r : Model) : Yes (asgn r) (seeds 21184) :=
  moveClause r 21184 (sparseMask 0x1792e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6192 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.2 h1

theorem seed21185 (r : Model) : Yes (asgn r) (seeds 21185) :=
  moveClause r 21185 (sparseMask 0x17a01b82e2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6192 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21186 (r : Model) : Yes (asgn r) (seeds 21186) :=
  moveClause r 21186 (sparseMask 0x2e2d2e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6193 r) rfl
  let h1 := neg h (eq6192 r) rfl
  h0.1 h1

theorem seed21187 (r : Model) : Yes (asgn r) (seeds 21187) :=
  moveClause r 21187 (sparseMask 0x90f2e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6193 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.1 h1

theorem seed21188 (r : Model) : Yes (asgn r) (seeds 21188) :=
  moveClause r 21188 (sparseMask 0x9052e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6193 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed21189 (r : Model) : Yes (asgn r) (seeds 21189) :=
  moveClause r 21189 (sparseMask 0x90609102e2e2e30) (by decide +kernel) fun h =>
  let h0 := pos h (eq6193 r) rfl
  let h1 := pos h (eq6192 r) rfl
  let h2 := pos h (eq1161 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21191 (r : Model) : Yes (asgn r) (seeds 21191) :=
  moveClause r 21191 (sparseMask 0x572e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq6194 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed21192 (r : Model) : Yes (asgn r) (seeds 21192) :=
  moveClause r 21192 (sparseMask 0x4d2e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq6194 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed21193 (r : Model) : Yes (asgn r) (seeds 21193) :=
  moveClause r 21193 (sparseMask 0x4e00582e32) (by decide +kernel) fun h =>
  let h0 := pos h (eq6194 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21194 (r : Model) : Yes (asgn r) (seeds 21194) :=
  moveClause r 21194 (sparseMask 0x2e312e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6195 r) rfl
  let h1 := neg h (eq6194 r) rfl
  h0.1 h1

theorem seed21195 (r : Model) : Yes (asgn r) (seeds 21195) :=
  moveClause r 21195 (sparseMask 0x5b2e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6195 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.1 h1

theorem seed21196 (r : Model) : Yes (asgn r) (seeds 21196) :=
  moveClause r 21196 (sparseMask 0x512e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq6195 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed21197 (r : Model) : Yes (asgn r) (seeds 21197) :=
  moveClause r 21197 (sparseMask 0x52005c2e322e34) (by decide +kernel) fun h =>
  let h0 := pos h (eq6195 r) rfl
  let h1 := pos h (eq6194 r) rfl
  let h2 := pos h (eq47 r) rfl
  let h3 := pos h (eq42 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21198 (r : Model) : Yes (asgn r) (seeds 21198) :=
  moveClause r 21198 (sparseMask 0x1c00222e36) (by decide +kernel) fun h =>
  let h0 := pos h (eq6196 r) rfl
  let h1 := pos h (eq18 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21199 (r : Model) : Yes (asgn r) (seeds 21199) :=
  moveClause r 21199 (sparseMask 0x2e352e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6197 r) rfl
  let h1 := neg h (eq6196 r) rfl
  h0.1 h1

theorem seed21200 (r : Model) : Yes (asgn r) (seeds 21200) :=
  moveClause r 21200 (sparseMask 0x1f72e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6197 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.1 h1

theorem seed21201 (r : Model) : Yes (asgn r) (seeds 21201) :=
  moveClause r 21201 (sparseMask 0x1f12e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq6197 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed21202 (r : Model) : Yes (asgn r) (seeds 21202) :=
  moveClause r 21202 (sparseMask 0x812e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq6198 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed21203 (r : Model) : Yes (asgn r) (seeds 21203) :=
  moveClause r 21203 (sparseMask 0x7d2e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq6198 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed21204 (r : Model) : Yes (asgn r) (seeds 21204) :=
  moveClause r 21204 (sparseMask 0x7e00822e3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6198 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21205 (r : Model) : Yes (asgn r) (seeds 21205) :=
  moveClause r 21205 (sparseMask 0x2e392e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6199 r) rfl
  let h1 := neg h (eq6198 r) rfl
  h0.1 h1

theorem seed21206 (r : Model) : Yes (asgn r) (seeds 21206) :=
  moveClause r 21206 (sparseMask 0x30b2e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6199 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.1 h1

theorem seed21207 (r : Model) : Yes (asgn r) (seeds 21207) :=
  moveClause r 21207 (sparseMask 0x3052e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6199 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed21208 (r : Model) : Yes (asgn r) (seeds 21208) :=
  moveClause r 21208 (sparseMask 0x306030c2e3a2e3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6199 r) rfl
  let h1 := pos h (eq6198 r) rfl
  let h2 := pos h (eq391 r) rfl
  let h3 := pos h (eq388 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21209 (r : Model) : Yes (asgn r) (seeds 21209) :=
  moveClause r 21209 (sparseMask 0xbb2e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6200 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed21210 (r : Model) : Yes (asgn r) (seeds 21210) :=
  moveClause r 21210 (sparseMask 0xb72e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6200 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed21211 (r : Model) : Yes (asgn r) (seeds 21211) :=
  moveClause r 21211 (sparseMask 0xb800bc2e3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6200 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21212 (r : Model) : Yes (asgn r) (seeds 21212) :=
  moveClause r 21212 (sparseMask 0x2e3d2e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6201 r) rfl
  let h1 := neg h (eq6200 r) rfl
  h0.1 h1

theorem seed21213 (r : Model) : Yes (asgn r) (seeds 21213) :=
  moveClause r 21213 (sparseMask 0x4192e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6201 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.1 h1

theorem seed21214 (r : Model) : Yes (asgn r) (seeds 21214) :=
  moveClause r 21214 (sparseMask 0x4132e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6201 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed21215 (r : Model) : Yes (asgn r) (seeds 21215) :=
  moveClause r 21215 (sparseMask 0x414041a2e3e2e40) (by decide +kernel) fun h =>
  let h0 := pos h (eq6201 r) rfl
  let h1 := pos h (eq6200 r) rfl
  let h2 := pos h (eq526 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21216 (r : Model) : Yes (asgn r) (seeds 21216) :=
  moveClause r 21216 (sparseMask 0xf52e41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6202 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed21217 (r : Model) : Yes (asgn r) (seeds 21217) :=
  moveClause r 21217 (sparseMask 0xf12e41) (by decide +kernel) fun h =>
  let h0 := neg h (eq6202 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed21218 (r : Model) : Yes (asgn r) (seeds 21218) :=
  moveClause r 21218 (sparseMask 0xf200f62e42) (by decide +kernel) fun h =>
  let h0 := pos h (eq6202 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21219 (r : Model) : Yes (asgn r) (seeds 21219) :=
  moveClause r 21219 (sparseMask 0x2e412e43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6203 r) rfl
  let h1 := neg h (eq6202 r) rfl
  h0.1 h1

theorem seed21220 (r : Model) : Yes (asgn r) (seeds 21220) :=
  moveClause r 21220 (sparseMask 0x5212e43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6203 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.1 h1

theorem seed21221 (r : Model) : Yes (asgn r) (seeds 21221) :=
  moveClause r 21221 (sparseMask 0x51b2e43) (by decide +kernel) fun h =>
  let h0 := neg h (eq6203 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed21222 (r : Model) : Yes (asgn r) (seeds 21222) :=
  moveClause r 21222 (sparseMask 0x51c05222e422e44) (by decide +kernel) fun h =>
  let h0 := pos h (eq6203 r) rfl
  let h1 := pos h (eq6202 r) rfl
  let h2 := pos h (eq658 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21223 (r : Model) : Yes (asgn r) (seeds 21223) :=
  moveClause r 21223 (sparseMask 0x1272e45) (by decide +kernel) fun h =>
  let h0 := neg h (eq6204 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed21224 (r : Model) : Yes (asgn r) (seeds 21224) :=
  moveClause r 21224 (sparseMask 0x12401282e46) (by decide +kernel) fun h =>
  let h0 := pos h (eq6204 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21225 (r : Model) : Yes (asgn r) (seeds 21225) :=
  moveClause r 21225 (sparseMask 0x2e452e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6205 r) rfl
  let h1 := neg h (eq6204 r) rfl
  h0.1 h1

theorem seed21226 (r : Model) : Yes (asgn r) (seeds 21226) :=
  moveClause r 21226 (sparseMask 0x61b2e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6205 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.1 h1

theorem seed21227 (r : Model) : Yes (asgn r) (seeds 21227) :=
  moveClause r 21227 (sparseMask 0x6152e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq6205 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed21228 (r : Model) : Yes (asgn r) (seeds 21228) :=
  moveClause r 21228 (sparseMask 0x616061c2e462e48) (by decide +kernel) fun h =>
  let h0 := pos h (eq6205 r) rfl
  let h1 := pos h (eq6204 r) rfl
  let h2 := pos h (eq783 r) rfl
  let h3 := pos h (eq780 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21229 (r : Model) : Yes (asgn r) (seeds 21229) :=
  moveClause r 21229 (sparseMask 0x1532e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6206 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed21230 (r : Model) : Yes (asgn r) (seeds 21230) :=
  moveClause r 21230 (sparseMask 0x14f2e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq6206 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.2 h1

theorem seed21231 (r : Model) : Yes (asgn r) (seeds 21231) :=
  moveClause r 21231 (sparseMask 0x15001542e4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6206 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21232 (r : Model) : Yes (asgn r) (seeds 21232) :=
  moveClause r 21232 (sparseMask 0x2e492e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6207 r) rfl
  let h1 := neg h (eq6206 r) rfl
  h0.1 h1

theorem seed21233 (r : Model) : Yes (asgn r) (seeds 21233) :=
  moveClause r 21233 (sparseMask 0x6f92e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6207 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.1 h1

theorem seed21234 (r : Model) : Yes (asgn r) (seeds 21234) :=
  moveClause r 21234 (sparseMask 0x6f32e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6207 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed21235 (r : Model) : Yes (asgn r) (seeds 21235) :=
  moveClause r 21235 (sparseMask 0x6f406fa2e4a2e4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6207 r) rfl
  let h1 := pos h (eq6206 r) rfl
  let h2 := pos h (eq894 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed21236 (r : Model) : Yes (asgn r) (seeds 21236) :=
  moveClause r 21236 (sparseMask 0x1752e4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6208 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.2 h1

theorem seed21237 (r : Model) : Yes (asgn r) (seeds 21237) :=
  moveClause r 21237 (sparseMask 0x176017a2e4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6208 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21238 (r : Model) : Yes (asgn r) (seeds 21238) :=
  moveClause r 21238 (sparseMask 0x2e4d2e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6209 r) rfl
  let h1 := neg h (eq6208 r) rfl
  h0.1 h1

theorem seed21239 (r : Model) : Yes (asgn r) (seeds 21239) :=
  moveClause r 21239 (sparseMask 0x7c12e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6209 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.1 h1

end ElevenFiveSAT
