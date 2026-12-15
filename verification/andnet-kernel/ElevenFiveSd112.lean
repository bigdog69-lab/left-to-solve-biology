import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20160 (r : Model) : Yes (asgn r) (seeds 20160) :=
  moveClause r 20160 (sparseMask 0x2b7d2b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5849 r) rfl
  let h1 := neg h (eq5848 r) rfl
  h0.1 h1

theorem seed20161 (r : Model) : Yes (asgn r) (seeds 20161) :=
  moveClause r 20161 (sparseMask 0xb0b2b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5849 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed20162 (r : Model) : Yes (asgn r) (seeds 20162) :=
  moveClause r 20162 (sparseMask 0x8732b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5849 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed20163 (r : Model) : Yes (asgn r) (seeds 20163) :=
  moveClause r 20163 (sparseMask 0x8740b0c2b7e2b80) (by decide +kernel) fun h =>
  let h0 := pos h (eq5849 r) rfl
  let h1 := pos h (eq5848 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20164 (r : Model) : Yes (asgn r) (seeds 20164) :=
  moveClause r 20164 (sparseMask 0x1b72b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5850 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed20165 (r : Model) : Yes (asgn r) (seeds 20165) :=
  moveClause r 20165 (sparseMask 0xbf2b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq5850 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed20166 (r : Model) : Yes (asgn r) (seeds 20166) :=
  moveClause r 20166 (sparseMask 0xc001b82b82) (by decide +kernel) fun h =>
  let h0 := pos h (eq5850 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20167 (r : Model) : Yes (asgn r) (seeds 20167) :=
  moveClause r 20167 (sparseMask 0x2b812b83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5851 r) rfl
  let h1 := neg h (eq5850 r) rfl
  h0.1 h1

theorem seed20168 (r : Model) : Yes (asgn r) (seeds 20168) :=
  moveClause r 20168 (sparseMask 0xb152b83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5851 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed20169 (r : Model) : Yes (asgn r) (seeds 20169) :=
  moveClause r 20169 (sparseMask 0x9812b83) (by decide +kernel) fun h =>
  let h0 := neg h (eq5851 r) rfl
  let h1 := neg h (eq1218 r) rfl
  h0.2.2 h1

theorem seed20170 (r : Model) : Yes (asgn r) (seeds 20170) :=
  moveClause r 20170 (sparseMask 0x9820b162b822b84) (by decide +kernel) fun h =>
  let h0 := pos h (eq5851 r) rfl
  let h1 := pos h (eq5850 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1218 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20172 (r : Model) : Yes (asgn r) (seeds 20172) :=
  moveClause r 20172 (sparseMask 0xa72b85) (by decide +kernel) fun h =>
  let h0 := neg h (eq5852 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed20173 (r : Model) : Yes (asgn r) (seeds 20173) :=
  moveClause r 20173 (sparseMask 0x6200a82b86) (by decide +kernel) fun h =>
  let h0 := pos h (eq5852 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20174 (r : Model) : Yes (asgn r) (seeds 20174) :=
  moveClause r 20174 (sparseMask 0x2b852b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5853 r) rfl
  let h1 := neg h (eq5852 r) rfl
  h0.1 h1

theorem seed20175 (r : Model) : Yes (asgn r) (seeds 20175) :=
  moveClause r 20175 (sparseMask 0x9e92b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5853 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed20176 (r : Model) : Yes (asgn r) (seeds 20176) :=
  moveClause r 20176 (sparseMask 0x652b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq5853 r) rfl
  let h1 := neg h (eq52 r) rfl
  h0.2.2 h1

theorem seed20177 (r : Model) : Yes (asgn r) (seeds 20177) :=
  moveClause r 20177 (sparseMask 0x6609ea2b862b88) (by decide +kernel) fun h =>
  let h0 := pos h (eq5853 r) rfl
  let h1 := pos h (eq5852 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq52 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20178 (r : Model) : Yes (asgn r) (seeds 20178) :=
  moveClause r 20178 (sparseMask 0x2272b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq5854 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed20179 (r : Model) : Yes (asgn r) (seeds 20179) :=
  moveClause r 20179 (sparseMask 0x272b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq5854 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed20180 (r : Model) : Yes (asgn r) (seeds 20180) :=
  moveClause r 20180 (sparseMask 0x2802282b8a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5854 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20181 (r : Model) : Yes (asgn r) (seeds 20181) :=
  moveClause r 20181 (sparseMask 0x2b892b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5855 r) rfl
  let h1 := neg h (eq5854 r) rfl
  h0.1 h1

theorem seed20182 (r : Model) : Yes (asgn r) (seeds 20182) :=
  moveClause r 20182 (sparseMask 0xac32b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5855 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed20183 (r : Model) : Yes (asgn r) (seeds 20183) :=
  moveClause r 20183 (sparseMask 0x1fd2b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5855 r) rfl
  let h1 := neg h (eq256 r) rfl
  h0.2.2 h1

theorem seed20184 (r : Model) : Yes (asgn r) (seeds 20184) :=
  moveClause r 20184 (sparseMask 0x1fe0ac42b8a2b8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5855 r) rfl
  let h1 := pos h (eq5854 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq256 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20185 (r : Model) : Yes (asgn r) (seeds 20185) :=
  moveClause r 20185 (sparseMask 0x3352b8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5856 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed20186 (r : Model) : Yes (asgn r) (seeds 20186) :=
  moveClause r 20186 (sparseMask 0x8603362b8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5856 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20187 (r : Model) : Yes (asgn r) (seeds 20187) :=
  moveClause r 20187 (sparseMask 0x2b8d2b8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5857 r) rfl
  let h1 := neg h (eq5856 r) rfl
  h0.1 h1

theorem seed20188 (r : Model) : Yes (asgn r) (seeds 20188) :=
  moveClause r 20188 (sparseMask 0xad12b8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5857 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed20189 (r : Model) : Yes (asgn r) (seeds 20189) :=
  moveClause r 20189 (sparseMask 0x3112b8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5857 r) rfl
  let h1 := neg h (eq394 r) rfl
  h0.2.2 h1

theorem seed20190 (r : Model) : Yes (asgn r) (seeds 20190) :=
  moveClause r 20190 (sparseMask 0x3120ad22b8e2b90) (by decide +kernel) fun h =>
  let h0 := pos h (eq5857 r) rfl
  let h1 := pos h (eq5856 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq394 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20191 (r : Model) : Yes (asgn r) (seeds 20191) :=
  moveClause r 20191 (sparseMask 0x45f2b91) (by decide +kernel) fun h =>
  let h0 := neg h (eq5858 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20192 (r : Model) : Yes (asgn r) (seeds 20192) :=
  moveClause r 20192 (sparseMask 0xf92b91) (by decide +kernel) fun h =>
  let h0 := neg h (eq5858 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20193 (r : Model) : Yes (asgn r) (seeds 20193) :=
  moveClause r 20193 (sparseMask 0xfa04602b92) (by decide +kernel) fun h =>
  let h0 := pos h (eq5858 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20194 (r : Model) : Yes (asgn r) (seeds 20194) :=
  moveClause r 20194 (sparseMask 0x2b912b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5859 r) rfl
  let h1 := neg h (eq5858 r) rfl
  h0.1 h1

theorem seed20195 (r : Model) : Yes (asgn r) (seeds 20195) :=
  moveClause r 20195 (sparseMask 0xadf2b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5859 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed20196 (r : Model) : Yes (asgn r) (seeds 20196) :=
  moveClause r 20196 (sparseMask 0x5272b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq5859 r) rfl
  let h1 := neg h (eq661 r) rfl
  h0.2.2 h1

theorem seed20197 (r : Model) : Yes (asgn r) (seeds 20197) :=
  moveClause r 20197 (sparseMask 0x5280ae02b922b94) (by decide +kernel) fun h =>
  let h0 := pos h (eq5859 r) rfl
  let h1 := pos h (eq5858 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq661 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20198 (r : Model) : Yes (asgn r) (seeds 20198) :=
  moveClause r 20198 (sparseMask 0x12b2b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5860 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed20199 (r : Model) : Yes (asgn r) (seeds 20199) :=
  moveClause r 20199 (sparseMask 0xab2b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq5860 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20200 (r : Model) : Yes (asgn r) (seeds 20200) :=
  moveClause r 20200 (sparseMask 0xac012c2b96) (by decide +kernel) fun h =>
  let h0 := pos h (eq5860 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20201 (r : Model) : Yes (asgn r) (seeds 20201) :=
  moveClause r 20201 (sparseMask 0x2b952b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5861 r) rfl
  let h1 := neg h (eq5860 r) rfl
  h0.1 h1

theorem seed20202 (r : Model) : Yes (asgn r) (seeds 20202) :=
  moveClause r 20202 (sparseMask 0xaed2b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5861 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed20203 (r : Model) : Yes (asgn r) (seeds 20203) :=
  moveClause r 20203 (sparseMask 0x6212b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq5861 r) rfl
  let h1 := neg h (eq786 r) rfl
  h0.2.2 h1

theorem seed20204 (r : Model) : Yes (asgn r) (seeds 20204) :=
  moveClause r 20204 (sparseMask 0x6220aee2b962b98) (by decide +kernel) fun h =>
  let h0 := pos h (eq5861 r) rfl
  let h1 := pos h (eq5860 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq786 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20205 (r : Model) : Yes (asgn r) (seeds 20205) :=
  moveClause r 20205 (sparseMask 0x1572b99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5862 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed20206 (r : Model) : Yes (asgn r) (seeds 20206) :=
  moveClause r 20206 (sparseMask 0xaf2b99) (by decide +kernel) fun h =>
  let h0 := neg h (eq5862 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed20207 (r : Model) : Yes (asgn r) (seeds 20207) :=
  moveClause r 20207 (sparseMask 0xb001582b9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5862 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20208 (r : Model) : Yes (asgn r) (seeds 20208) :=
  moveClause r 20208 (sparseMask 0x2b992b9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5863 r) rfl
  let h1 := neg h (eq5862 r) rfl
  h0.1 h1

theorem seed20209 (r : Model) : Yes (asgn r) (seeds 20209) :=
  moveClause r 20209 (sparseMask 0xaf92b9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5863 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed20210 (r : Model) : Yes (asgn r) (seeds 20210) :=
  moveClause r 20210 (sparseMask 0x6ff2b9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5863 r) rfl
  let h1 := neg h (eq897 r) rfl
  h0.2.2 h1

theorem seed20211 (r : Model) : Yes (asgn r) (seeds 20211) :=
  moveClause r 20211 (sparseMask 0x7000afa2b9a2b9c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5863 r) rfl
  let h1 := pos h (eq5862 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq897 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20212 (r : Model) : Yes (asgn r) (seeds 20212) :=
  moveClause r 20212 (sparseMask 0x17d2b9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5864 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed20213 (r : Model) : Yes (asgn r) (seeds 20213) :=
  moveClause r 20213 (sparseMask 0xb32b9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5864 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed20214 (r : Model) : Yes (asgn r) (seeds 20214) :=
  moveClause r 20214 (sparseMask 0xb4017e2b9e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5864 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20215 (r : Model) : Yes (asgn r) (seeds 20215) :=
  moveClause r 20215 (sparseMask 0x2b9d2b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5865 r) rfl
  let h1 := neg h (eq5864 r) rfl
  h0.1 h1

theorem seed20216 (r : Model) : Yes (asgn r) (seeds 20216) :=
  moveClause r 20216 (sparseMask 0xb032b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5865 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed20217 (r : Model) : Yes (asgn r) (seeds 20217) :=
  moveClause r 20217 (sparseMask 0x7c72b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5865 r) rfl
  let h1 := neg h (eq997 r) rfl
  h0.2.2 h1

theorem seed20218 (r : Model) : Yes (asgn r) (seeds 20218) :=
  moveClause r 20218 (sparseMask 0x7c80b042b9e2ba0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5865 r) rfl
  let h1 := pos h (eq5864 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq997 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20219 (r : Model) : Yes (asgn r) (seeds 20219) :=
  moveClause r 20219 (sparseMask 0x19d2ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5866 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed20220 (r : Model) : Yes (asgn r) (seeds 20220) :=
  moveClause r 20220 (sparseMask 0xb72ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5866 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed20221 (r : Model) : Yes (asgn r) (seeds 20221) :=
  moveClause r 20221 (sparseMask 0xb8019e2ba2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5866 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20222 (r : Model) : Yes (asgn r) (seeds 20222) :=
  moveClause r 20222 (sparseMask 0x2ba12ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5867 r) rfl
  let h1 := neg h (eq5866 r) rfl
  h0.1 h1

theorem seed20223 (r : Model) : Yes (asgn r) (seeds 20223) :=
  moveClause r 20223 (sparseMask 0xb0b2ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5867 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed20224 (r : Model) : Yes (asgn r) (seeds 20224) :=
  moveClause r 20224 (sparseMask 0x8792ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5867 r) rfl
  let h1 := neg h (eq1086 r) rfl
  h0.2.2 h1

theorem seed20225 (r : Model) : Yes (asgn r) (seeds 20225) :=
  moveClause r 20225 (sparseMask 0x87a0b0c2ba22ba4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5867 r) rfl
  let h1 := pos h (eq5866 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1086 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20226 (r : Model) : Yes (asgn r) (seeds 20226) :=
  moveClause r 20226 (sparseMask 0x1b72ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5868 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed20227 (r : Model) : Yes (asgn r) (seeds 20227) :=
  moveClause r 20227 (sparseMask 0xbb2ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5868 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed20228 (r : Model) : Yes (asgn r) (seeds 20228) :=
  moveClause r 20228 (sparseMask 0xbc01b82ba6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5868 r) rfl
  let h1 := pos h (eq221 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20229 (r : Model) : Yes (asgn r) (seeds 20229) :=
  moveClause r 20229 (sparseMask 0x2ba52ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5869 r) rfl
  let h1 := neg h (eq5868 r) rfl
  h0.1 h1

theorem seed20230 (r : Model) : Yes (asgn r) (seeds 20230) :=
  moveClause r 20230 (sparseMask 0xb112ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5869 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed20231 (r : Model) : Yes (asgn r) (seeds 20231) :=
  moveClause r 20231 (sparseMask 0x90f2ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5869 r) rfl
  let h1 := neg h (eq1161 r) rfl
  h0.2.2 h1

theorem seed20232 (r : Model) : Yes (asgn r) (seeds 20232) :=
  moveClause r 20232 (sparseMask 0x9100b122ba62ba8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5869 r) rfl
  let h1 := pos h (eq5868 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1161 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20234 (r : Model) : Yes (asgn r) (seeds 20234) :=
  moveClause r 20234 (sparseMask 0xe12ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5870 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20235 (r : Model) : Yes (asgn r) (seeds 20235) :=
  moveClause r 20235 (sparseMask 0x2f2ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5870 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.2 h1

theorem seed20236 (r : Model) : Yes (asgn r) (seeds 20236) :=
  moveClause r 20236 (sparseMask 0x3000e22baa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5870 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20237 (r : Model) : Yes (asgn r) (seeds 20237) :=
  moveClause r 20237 (sparseMask 0x2ba92bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5871 r) rfl
  let h1 := neg h (eq5870 r) rfl
  h0.1 h1

theorem seed20238 (r : Model) : Yes (asgn r) (seeds 20238) :=
  moveClause r 20238 (sparseMask 0x9fd2bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5871 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20239 (r : Model) : Yes (asgn r) (seeds 20239) :=
  moveClause r 20239 (sparseMask 0x332bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5871 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed20240 (r : Model) : Yes (asgn r) (seeds 20240) :=
  moveClause r 20240 (sparseMask 0x3409fe2baa2bac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5871 r) rfl
  let h1 := pos h (eq5870 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20241 (r : Model) : Yes (asgn r) (seeds 20241) :=
  moveClause r 20241 (sparseMask 0x2492bad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5872 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20242 (r : Model) : Yes (asgn r) (seeds 20242) :=
  moveClause r 20242 (sparseMask 0xa024a2bae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5872 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20243 (r : Model) : Yes (asgn r) (seeds 20243) :=
  moveClause r 20243 (sparseMask 0x2bad2baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5873 r) rfl
  let h1 := neg h (eq5872 r) rfl
  h0.1 h1

theorem seed20244 (r : Model) : Yes (asgn r) (seeds 20244) :=
  moveClause r 20244 (sparseMask 0xb252baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5873 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20245 (r : Model) : Yes (asgn r) (seeds 20245) :=
  moveClause r 20245 (sparseMask 0x1df2baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5873 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed20246 (r : Model) : Yes (asgn r) (seeds 20246) :=
  moveClause r 20246 (sparseMask 0x1e00b262bae2bb0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5873 r) rfl
  let h1 := pos h (eq5872 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20247 (r : Model) : Yes (asgn r) (seeds 20247) :=
  moveClause r 20247 (sparseMask 0x7203582bb2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5874 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20248 (r : Model) : Yes (asgn r) (seeds 20248) :=
  moveClause r 20248 (sparseMask 0x2bb12bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5875 r) rfl
  let h1 := neg h (eq5874 r) rfl
  h0.1 h1

theorem seed20249 (r : Model) : Yes (asgn r) (seeds 20249) :=
  moveClause r 20249 (sparseMask 0xb332bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5875 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20250 (r : Model) : Yes (asgn r) (seeds 20250) :=
  moveClause r 20250 (sparseMask 0x2f32bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5875 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed20251 (r : Model) : Yes (asgn r) (seeds 20251) :=
  moveClause r 20251 (sparseMask 0x45f2bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5876 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20252 (r : Model) : Yes (asgn r) (seeds 20252) :=
  moveClause r 20252 (sparseMask 0xac04602bb6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5876 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20253 (r : Model) : Yes (asgn r) (seeds 20253) :=
  moveClause r 20253 (sparseMask 0x2bb52bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5877 r) rfl
  let h1 := neg h (eq5876 r) rfl
  h0.1 h1

theorem seed20254 (r : Model) : Yes (asgn r) (seeds 20254) :=
  moveClause r 20254 (sparseMask 0xb412bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5877 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20255 (r : Model) : Yes (asgn r) (seeds 20255) :=
  moveClause r 20255 (sparseMask 0x4012bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5877 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed20256 (r : Model) : Yes (asgn r) (seeds 20256) :=
  moveClause r 20256 (sparseMask 0x4020b422bb62bb8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5877 r) rfl
  let h1 := pos h (eq5876 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq514 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20257 (r : Model) : Yes (asgn r) (seeds 20257) :=
  moveClause r 20257 (sparseMask 0xea011c2bba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5878 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20258 (r : Model) : Yes (asgn r) (seeds 20258) :=
  moveClause r 20258 (sparseMask 0x2bb92bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5879 r) rfl
  let h1 := neg h (eq5878 r) rfl
  h0.1 h1

theorem seed20259 (r : Model) : Yes (asgn r) (seeds 20259) :=
  moveClause r 20259 (sparseMask 0xb592bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5879 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed20260 (r : Model) : Yes (asgn r) (seeds 20260) :=
  moveClause r 20260 (sparseMask 0x6e72bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5879 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed20261 (r : Model) : Yes (asgn r) (seeds 20261) :=
  moveClause r 20261 (sparseMask 0x11f2bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5880 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed20262 (r : Model) : Yes (asgn r) (seeds 20262) :=
  moveClause r 20262 (sparseMask 0xed2bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5880 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20263 (r : Model) : Yes (asgn r) (seeds 20263) :=
  moveClause r 20263 (sparseMask 0xee01202bbe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5880 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20264 (r : Model) : Yes (asgn r) (seeds 20264) :=
  moveClause r 20264 (sparseMask 0x2bbd2bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5881 r) rfl
  let h1 := neg h (eq5880 r) rfl
  h0.1 h1

theorem seed20265 (r : Model) : Yes (asgn r) (seeds 20265) :=
  moveClause r 20265 (sparseMask 0xb632bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5881 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed20266 (r : Model) : Yes (asgn r) (seeds 20266) :=
  moveClause r 20266 (sparseMask 0x7b12bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5881 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed20267 (r : Model) : Yes (asgn r) (seeds 20267) :=
  moveClause r 20267 (sparseMask 0x7b20b642bbe2bc0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5881 r) rfl
  let h1 := pos h (eq5880 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20268 (r : Model) : Yes (asgn r) (seeds 20268) :=
  moveClause r 20268 (sparseMask 0xf12bc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5882 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20269 (r : Model) : Yes (asgn r) (seeds 20269) :=
  moveClause r 20269 (sparseMask 0xf201242bc2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5882 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20270 (r : Model) : Yes (asgn r) (seeds 20270) :=
  moveClause r 20270 (sparseMask 0x2bc12bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5883 r) rfl
  let h1 := neg h (eq5882 r) rfl
  h0.1 h1

theorem seed20271 (r : Model) : Yes (asgn r) (seeds 20271) :=
  moveClause r 20271 (sparseMask 0xb6b2bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5883 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed20272 (r : Model) : Yes (asgn r) (seeds 20272) :=
  moveClause r 20272 (sparseMask 0x8652bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5883 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed20273 (r : Model) : Yes (asgn r) (seeds 20273) :=
  moveClause r 20273 (sparseMask 0x8660b6c2bc22bc4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5883 r) rfl
  let h1 := pos h (eq5882 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20274 (r : Model) : Yes (asgn r) (seeds 20274) :=
  moveClause r 20274 (sparseMask 0xf601282bc6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5884 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20275 (r : Model) : Yes (asgn r) (seeds 20275) :=
  moveClause r 20275 (sparseMask 0x2bc52bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5885 r) rfl
  let h1 := neg h (eq5884 r) rfl
  h0.1 h1

theorem seed20276 (r : Model) : Yes (asgn r) (seeds 20276) :=
  moveClause r 20276 (sparseMask 0xb712bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5885 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed20277 (r : Model) : Yes (asgn r) (seeds 20277) :=
  moveClause r 20277 (sparseMask 0x8fd2bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5885 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed20278 (r : Model) : Yes (asgn r) (seeds 20278) :=
  moveClause r 20278 (sparseMask 0x12b2bc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5886 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed20279 (r : Model) : Yes (asgn r) (seeds 20279) :=
  moveClause r 20279 (sparseMask 0xf92bc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5886 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20280 (r : Model) : Yes (asgn r) (seeds 20280) :=
  moveClause r 20280 (sparseMask 0xfa012c2bca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5886 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20281 (r : Model) : Yes (asgn r) (seeds 20281) :=
  moveClause r 20281 (sparseMask 0x2bc92bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5887 r) rfl
  let h1 := neg h (eq5886 r) rfl
  h0.1 h1

theorem seed20282 (r : Model) : Yes (asgn r) (seeds 20282) :=
  moveClause r 20282 (sparseMask 0xb752bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5887 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed20283 (r : Model) : Yes (asgn r) (seeds 20283) :=
  moveClause r 20283 (sparseMask 0x9712bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5887 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed20285 (r : Model) : Yes (asgn r) (seeds 20285) :=
  moveClause r 20285 (sparseMask 0xe12bcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5888 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20286 (r : Model) : Yes (asgn r) (seeds 20286) :=
  moveClause r 20286 (sparseMask 0x3a00e22bce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5888 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20287 (r : Model) : Yes (asgn r) (seeds 20287) :=
  moveClause r 20287 (sparseMask 0x2bcd2bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5889 r) rfl
  let h1 := neg h (eq5888 r) rfl
  h0.1 h1

theorem seed20288 (r : Model) : Yes (asgn r) (seeds 20288) :=
  moveClause r 20288 (sparseMask 0x9fd2bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5889 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20289 (r : Model) : Yes (asgn r) (seeds 20289) :=
  moveClause r 20289 (sparseMask 0x3d2bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5889 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed20290 (r : Model) : Yes (asgn r) (seeds 20290) :=
  moveClause r 20290 (sparseMask 0x3e09fe2bce2bd0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5889 r) rfl
  let h1 := pos h (eq5888 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20291 (r : Model) : Yes (asgn r) (seeds 20291) :=
  moveClause r 20291 (sparseMask 0x2492bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5890 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20292 (r : Model) : Yes (asgn r) (seeds 20292) :=
  moveClause r 20292 (sparseMask 0xf2bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5890 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed20293 (r : Model) : Yes (asgn r) (seeds 20293) :=
  moveClause r 20293 (sparseMask 0x10024a2bd2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5890 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20294 (r : Model) : Yes (asgn r) (seeds 20294) :=
  moveClause r 20294 (sparseMask 0x2bd12bd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5891 r) rfl
  let h1 := neg h (eq5890 r) rfl
  h0.1 h1

theorem seed20295 (r : Model) : Yes (asgn r) (seeds 20295) :=
  moveClause r 20295 (sparseMask 0xb252bd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5891 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20296 (r : Model) : Yes (asgn r) (seeds 20296) :=
  moveClause r 20296 (sparseMask 0x1e52bd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5891 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed20297 (r : Model) : Yes (asgn r) (seeds 20297) :=
  moveClause r 20297 (sparseMask 0x1e60b262bd22bd4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5891 r) rfl
  let h1 := pos h (eq5890 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq244 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20298 (r : Model) : Yes (asgn r) (seeds 20298) :=
  moveClause r 20298 (sparseMask 0x3572bd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5892 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed20299 (r : Model) : Yes (asgn r) (seeds 20299) :=
  moveClause r 20299 (sparseMask 0x7603582bd6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5892 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20300 (r : Model) : Yes (asgn r) (seeds 20300) :=
  moveClause r 20300 (sparseMask 0x2bd52bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5893 r) rfl
  let h1 := neg h (eq5892 r) rfl
  h0.1 h1

theorem seed20301 (r : Model) : Yes (asgn r) (seeds 20301) :=
  moveClause r 20301 (sparseMask 0xb332bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5893 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20302 (r : Model) : Yes (asgn r) (seeds 20302) :=
  moveClause r 20302 (sparseMask 0x2f92bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5893 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed20303 (r : Model) : Yes (asgn r) (seeds 20303) :=
  moveClause r 20303 (sparseMask 0x2fa0b342bd62bd8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5893 r) rfl
  let h1 := pos h (eq5892 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20304 (r : Model) : Yes (asgn r) (seeds 20304) :=
  moveClause r 20304 (sparseMask 0x45f2bd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5894 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20305 (r : Model) : Yes (asgn r) (seeds 20305) :=
  moveClause r 20305 (sparseMask 0xaf2bd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5894 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed20306 (r : Model) : Yes (asgn r) (seeds 20306) :=
  moveClause r 20306 (sparseMask 0xb004602bda) (by decide +kernel) fun h =>
  let h0 := pos h (eq5894 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20307 (r : Model) : Yes (asgn r) (seeds 20307) :=
  moveClause r 20307 (sparseMask 0x2bd92bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5895 r) rfl
  let h1 := neg h (eq5894 r) rfl
  h0.1 h1

theorem seed20308 (r : Model) : Yes (asgn r) (seeds 20308) :=
  moveClause r 20308 (sparseMask 0xb412bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5895 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20309 (r : Model) : Yes (asgn r) (seeds 20309) :=
  moveClause r 20309 (sparseMask 0x4072bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5895 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed20310 (r : Model) : Yes (asgn r) (seeds 20310) :=
  moveClause r 20310 (sparseMask 0x4080b422bda2bdc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5895 r) rfl
  let h1 := pos h (eq5894 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20311 (r : Model) : Yes (asgn r) (seeds 20311) :=
  moveClause r 20311 (sparseMask 0xe6011c2bde) (by decide +kernel) fun h =>
  let h0 := pos h (eq5896 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20312 (r : Model) : Yes (asgn r) (seeds 20312) :=
  moveClause r 20312 (sparseMask 0x2bdd2bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5897 r) rfl
  let h1 := neg h (eq5896 r) rfl
  h0.1 h1

theorem seed20313 (r : Model) : Yes (asgn r) (seeds 20313) :=
  moveClause r 20313 (sparseMask 0xb4d2bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5897 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed20314 (r : Model) : Yes (asgn r) (seeds 20314) :=
  moveClause r 20314 (sparseMask 0x6092bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5897 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed20315 (r : Model) : Yes (asgn r) (seeds 20315) :=
  moveClause r 20315 (sparseMask 0x14b2be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5898 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed20316 (r : Model) : Yes (asgn r) (seeds 20316) :=
  moveClause r 20316 (sparseMask 0xed2be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5898 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20317 (r : Model) : Yes (asgn r) (seeds 20317) :=
  moveClause r 20317 (sparseMask 0xee014c2be2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5898 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20318 (r : Model) : Yes (asgn r) (seeds 20318) :=
  moveClause r 20318 (sparseMask 0x2be12be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5899 r) rfl
  let h1 := neg h (eq5898 r) rfl
  h0.1 h1

theorem seed20319 (r : Model) : Yes (asgn r) (seeds 20319) :=
  moveClause r 20319 (sparseMask 0xb632be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5899 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed20320 (r : Model) : Yes (asgn r) (seeds 20320) :=
  moveClause r 20320 (sparseMask 0x7b52be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5899 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed20321 (r : Model) : Yes (asgn r) (seeds 20321) :=
  moveClause r 20321 (sparseMask 0x7b60b642be22be4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5899 r) rfl
  let h1 := pos h (eq5898 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20322 (r : Model) : Yes (asgn r) (seeds 20322) :=
  moveClause r 20322 (sparseMask 0x14f2be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5900 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed20323 (r : Model) : Yes (asgn r) (seeds 20323) :=
  moveClause r 20323 (sparseMask 0xf12be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5900 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20324 (r : Model) : Yes (asgn r) (seeds 20324) :=
  moveClause r 20324 (sparseMask 0xf201502be6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5900 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20325 (r : Model) : Yes (asgn r) (seeds 20325) :=
  moveClause r 20325 (sparseMask 0x2be52be7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5901 r) rfl
  let h1 := neg h (eq5900 r) rfl
  h0.1 h1

theorem seed20326 (r : Model) : Yes (asgn r) (seeds 20326) :=
  moveClause r 20326 (sparseMask 0xb6b2be7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5901 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed20327 (r : Model) : Yes (asgn r) (seeds 20327) :=
  moveClause r 20327 (sparseMask 0x8692be7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5901 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed20328 (r : Model) : Yes (asgn r) (seeds 20328) :=
  moveClause r 20328 (sparseMask 0x86a0b6c2be62be8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5901 r) rfl
  let h1 := pos h (eq5900 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20329 (r : Model) : Yes (asgn r) (seeds 20329) :=
  moveClause r 20329 (sparseMask 0x1532be9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5902 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed20330 (r : Model) : Yes (asgn r) (seeds 20330) :=
  moveClause r 20330 (sparseMask 0xf52be9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5902 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed20331 (r : Model) : Yes (asgn r) (seeds 20331) :=
  moveClause r 20331 (sparseMask 0xf601542bea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5902 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20332 (r : Model) : Yes (asgn r) (seeds 20332) :=
  moveClause r 20332 (sparseMask 0x2be92beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5903 r) rfl
  let h1 := neg h (eq5902 r) rfl
  h0.1 h1

theorem seed20333 (r : Model) : Yes (asgn r) (seeds 20333) :=
  moveClause r 20333 (sparseMask 0xb712beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5903 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed20334 (r : Model) : Yes (asgn r) (seeds 20334) :=
  moveClause r 20334 (sparseMask 0x9012beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5903 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed20335 (r : Model) : Yes (asgn r) (seeds 20335) :=
  moveClause r 20335 (sparseMask 0x9020b722bea2bec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5903 r) rfl
  let h1 := pos h (eq5902 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20336 (r : Model) : Yes (asgn r) (seeds 20336) :=
  moveClause r 20336 (sparseMask 0x1572bed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5904 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed20337 (r : Model) : Yes (asgn r) (seeds 20337) :=
  moveClause r 20337 (sparseMask 0xf92bed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5904 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20338 (r : Model) : Yes (asgn r) (seeds 20338) :=
  moveClause r 20338 (sparseMask 0xfa01582bee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5904 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20339 (r : Model) : Yes (asgn r) (seeds 20339) :=
  moveClause r 20339 (sparseMask 0x2bed2bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5905 r) rfl
  let h1 := neg h (eq5904 r) rfl
  h0.1 h1

end ElevenFiveSAT
