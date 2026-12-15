import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6121 (r : Model) : Yes (asgn r) (seeds 6121) :=
  moveClause r 6121 (sparseMask 0x1320ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1907 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6122 (r : Model) : Yes (asgn r) (seeds 6122) :=
  moveClause r 6122 (sparseMask 0x1360edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1908 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed6123 (r : Model) : Yes (asgn r) (seeds 6123) :=
  moveClause r 6123 (sparseMask 0x13e0edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1909 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed6124 (r : Model) : Yes (asgn r) (seeds 6124) :=
  moveClause r 6124 (sparseMask 0x1420edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1910 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6127 (r : Model) : Yes (asgn r) (seeds 6127) :=
  moveClause r 6127 (sparseMask 0x1ef02830783) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 8 6 h0 h1 h2

theorem seed6129 (r : Model) : Yes (asgn r) (seeds 6129) :=
  moveClause r 6129 (sparseMask 0x160ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1911 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6130 (r : Model) : Yes (asgn r) (seeds 6130) :=
  moveClause r 6130 (sparseMask 0x15e0ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1911 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6131 (r : Model) : Yes (asgn r) (seeds 6131) :=
  moveClause r 6131 (sparseMask 0x220ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1912 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6132 (r : Model) : Yes (asgn r) (seeds 6132) :=
  moveClause r 6132 (sparseMask 0x280ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1913 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6136 (r : Model) : Yes (asgn r) (seeds 6136) :=
  moveClause r 6136 (sparseMask 0x220ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1914 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6137 (r : Model) : Yes (asgn r) (seeds 6137) :=
  moveClause r 6137 (sparseMask 0x280ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1915 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6141 (r : Model) : Yes (asgn r) (seeds 6141) :=
  moveClause r 6141 (sparseMask 0x19d0eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1916 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6144 (r : Model) : Yes (asgn r) (seeds 6144) :=
  moveClause r 6144 (sparseMask 0x1ef02d50877) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 8 10 h0 h1 h2

theorem seed6148 (r : Model) : Yes (asgn r) (seeds 6148) :=
  moveClause r 6148 (sparseMask 0x101ad01f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.triangle 1 9 0 h0 h1 h2

theorem seed6150 (r : Model) : Yes (asgn r) (seeds 6150) :=
  moveClause r 6150 (sparseMask 0x80eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1917 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6151 (r : Model) : Yes (asgn r) (seeds 6151) :=
  moveClause r 6151 (sparseMask 0xe0eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1918 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6152 (r : Model) : Yes (asgn r) (seeds 6152) :=
  moveClause r 6152 (sparseMask 0x140ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1919 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6153 (r : Model) : Yes (asgn r) (seeds 6153) :=
  moveClause r 6153 (sparseMask 0x1a0ef3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1920 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6154 (r : Model) : Yes (asgn r) (seeds 6154) :=
  moveClause r 6154 (sparseMask 0x260ef5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1921 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6157 (r : Model) : Yes (asgn r) (seeds 6157) :=
  moveClause r 6157 (sparseMask 0x8c0ef7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1922 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed6158 (r : Model) : Yes (asgn r) (seeds 6158) :=
  moveClause r 6158 (sparseMask 0x900ef9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1923 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed6159 (r : Model) : Yes (asgn r) (seeds 6159) :=
  moveClause r 6159 (sparseMask 0x940efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1924 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed6160 (r : Model) : Yes (asgn r) (seeds 6160) :=
  moveClause r 6160 (sparseMask 0x1990efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1925 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed6161 (r : Model) : Yes (asgn r) (seeds 6161) :=
  moveClause r 6161 (sparseMask 0x980efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1925 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed6162 (r : Model) : Yes (asgn r) (seeds 6162) :=
  moveClause r 6162 (sparseMask 0x280eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1926 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6163 (r : Model) : Yes (asgn r) (seeds 6163) :=
  moveClause r 6163 (sparseMask 0xa00eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1926 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed6167 (r : Model) : Yes (asgn r) (seeds 6167) :=
  moveClause r 6167 (sparseMask 0x1270f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1927 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed6168 (r : Model) : Yes (asgn r) (seeds 6168) :=
  moveClause r 6168 (sparseMask 0xa0f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1927 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6169 (r : Model) : Yes (asgn r) (seeds 6169) :=
  moveClause r 6169 (sparseMask 0xc60f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1927 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6170 (r : Model) : Yes (asgn r) (seeds 6170) :=
  moveClause r 6170 (sparseMask 0x100f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1928 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6171 (r : Model) : Yes (asgn r) (seeds 6171) :=
  moveClause r 6171 (sparseMask 0xca0f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1928 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6172 (r : Model) : Yes (asgn r) (seeds 6172) :=
  moveClause r 6172 (sparseMask 0x160f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1929 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6173 (r : Model) : Yes (asgn r) (seeds 6173) :=
  moveClause r 6173 (sparseMask 0xce0f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1929 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6174 (r : Model) : Yes (asgn r) (seeds 6174) :=
  moveClause r 6174 (sparseMask 0x1c0f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1930 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6175 (r : Model) : Yes (asgn r) (seeds 6175) :=
  moveClause r 6175 (sparseMask 0xd20f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1930 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6176 (r : Model) : Yes (asgn r) (seeds 6176) :=
  moveClause r 6176 (sparseMask 0xda0f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1931 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6179 (r : Model) : Yes (asgn r) (seeds 6179) :=
  moveClause r 6179 (sparseMask 0x1f5024b05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 9 4 h0 h1 h2

theorem seed6181 (r : Model) : Yes (asgn r) (seeds 6181) :=
  moveClause r 6181 (sparseMask 0xa0f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1932 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6182 (r : Model) : Yes (asgn r) (seeds 6182) :=
  moveClause r 6182 (sparseMask 0x1000f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1932 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed6183 (r : Model) : Yes (asgn r) (seeds 6183) :=
  moveClause r 6183 (sparseMask 0x1530f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1933 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed6184 (r : Model) : Yes (asgn r) (seeds 6184) :=
  moveClause r 6184 (sparseMask 0x100f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1933 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6185 (r : Model) : Yes (asgn r) (seeds 6185) :=
  moveClause r 6185 (sparseMask 0x1040f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1933 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed6186 (r : Model) : Yes (asgn r) (seeds 6186) :=
  moveClause r 6186 (sparseMask 0x160f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1934 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6187 (r : Model) : Yes (asgn r) (seeds 6187) :=
  moveClause r 6187 (sparseMask 0x1080f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1934 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6188 (r : Model) : Yes (asgn r) (seeds 6188) :=
  moveClause r 6188 (sparseMask 0x1990f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1935 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed6189 (r : Model) : Yes (asgn r) (seeds 6189) :=
  moveClause r 6189 (sparseMask 0x1c0f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1935 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6190 (r : Model) : Yes (asgn r) (seeds 6190) :=
  moveClause r 6190 (sparseMask 0x10c0f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1935 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6191 (r : Model) : Yes (asgn r) (seeds 6191) :=
  moveClause r 6191 (sparseMask 0x1140f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1936 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6195 (r : Model) : Yes (asgn r) (seeds 6195) :=
  moveClause r 6195 (sparseMask 0x1530f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1937 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed6196 (r : Model) : Yes (asgn r) (seeds 6196) :=
  moveClause r 6196 (sparseMask 0x1320f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1937 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6197 (r : Model) : Yes (asgn r) (seeds 6197) :=
  moveClause r 6197 (sparseMask 0x160f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1938 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6198 (r : Model) : Yes (asgn r) (seeds 6198) :=
  moveClause r 6198 (sparseMask 0x1c0f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1939 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6199 (r : Model) : Yes (asgn r) (seeds 6199) :=
  moveClause r 6199 (sparseMask 0x1420f1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1940 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6202 (r : Model) : Yes (asgn r) (seeds 6202) :=
  moveClause r 6202 (sparseMask 0x1f502830793) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 9 6 h0 h1 h2

theorem seed6204 (r : Model) : Yes (asgn r) (seeds 6204) :=
  moveClause r 6204 (sparseMask 0x15e0f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1941 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6205 (r : Model) : Yes (asgn r) (seeds 6205) :=
  moveClause r 6205 (sparseMask 0x1990f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1942 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed6206 (r : Model) : Yes (asgn r) (seeds 6206) :=
  moveClause r 6206 (sparseMask 0x1620f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1942 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6207 (r : Model) : Yes (asgn r) (seeds 6207) :=
  moveClause r 6207 (sparseMask 0x16a0f21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1943 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6210 (r : Model) : Yes (asgn r) (seeds 6210) :=
  moveClause r 6210 (sparseMask 0x1f5029b084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq1064 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 9 7 h0 h1 h2

theorem seed6212 (r : Model) : Yes (asgn r) (seeds 6212) :=
  moveClause r 6212 (sparseMask 0x1c0f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1944 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6213 (r : Model) : Yes (asgn r) (seeds 6213) :=
  moveClause r 6213 (sparseMask 0x1840f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1944 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6214 (r : Model) : Yes (asgn r) (seeds 6214) :=
  moveClause r 6214 (sparseMask 0x18c0f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1945 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6218 (r : Model) : Yes (asgn r) (seeds 6218) :=
  moveClause r 6218 (sparseMask 0x280f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1946 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6219 (r : Model) : Yes (asgn r) (seeds 6219) :=
  moveClause r 6219 (sparseMask 0x1a80f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1946 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6226 (r : Model) : Yes (asgn r) (seeds 6226) :=
  moveClause r 6226 (sparseMask 0x80f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1947 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6227 (r : Model) : Yes (asgn r) (seeds 6227) :=
  moveClause r 6227 (sparseMask 0xe0f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1948 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6228 (r : Model) : Yes (asgn r) (seeds 6228) :=
  moveClause r 6228 (sparseMask 0x140f2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1949 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6229 (r : Model) : Yes (asgn r) (seeds 6229) :=
  moveClause r 6229 (sparseMask 0x1a0f2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1950 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6230 (r : Model) : Yes (asgn r) (seeds 6230) :=
  moveClause r 6230 (sparseMask 0x200f31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1951 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6233 (r : Model) : Yes (asgn r) (seeds 6233) :=
  moveClause r 6233 (sparseMask 0xa0f33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1952 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6234 (r : Model) : Yes (asgn r) (seeds 6234) :=
  moveClause r 6234 (sparseMask 0x8c0f33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1952 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed6235 (r : Model) : Yes (asgn r) (seeds 6235) :=
  moveClause r 6235 (sparseMask 0x100f35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1953 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6236 (r : Model) : Yes (asgn r) (seeds 6236) :=
  moveClause r 6236 (sparseMask 0x900f35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1953 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed6237 (r : Model) : Yes (asgn r) (seeds 6237) :=
  moveClause r 6237 (sparseMask 0x17d0f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1954 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6238 (r : Model) : Yes (asgn r) (seeds 6238) :=
  moveClause r 6238 (sparseMask 0x160f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1954 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6239 (r : Model) : Yes (asgn r) (seeds 6239) :=
  moveClause r 6239 (sparseMask 0x940f37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1954 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed6240 (r : Model) : Yes (asgn r) (seeds 6240) :=
  moveClause r 6240 (sparseMask 0x19d0f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1955 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6241 (r : Model) : Yes (asgn r) (seeds 6241) :=
  moveClause r 6241 (sparseMask 0x1c0f39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1955 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6242 (r : Model) : Yes (asgn r) (seeds 6242) :=
  moveClause r 6242 (sparseMask 0x220f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1956 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6243 (r : Model) : Yes (asgn r) (seeds 6243) :=
  moveClause r 6243 (sparseMask 0x9c0f3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1956 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed6246 (r : Model) : Yes (asgn r) (seeds 6246) :=
  moveClause r 6246 (sparseMask 0x1fb022904eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 10 3 h0 h1 h2

theorem seed6248 (r : Model) : Yes (asgn r) (seeds 6248) :=
  moveClause r 6248 (sparseMask 0xc60f3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1957 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6249 (r : Model) : Yes (asgn r) (seeds 6249) :=
  moveClause r 6249 (sparseMask 0x1570f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1958 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed6250 (r : Model) : Yes (asgn r) (seeds 6250) :=
  moveClause r 6250 (sparseMask 0xca0f3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1958 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6251 (r : Model) : Yes (asgn r) (seeds 6251) :=
  moveClause r 6251 (sparseMask 0x17d0f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1959 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6252 (r : Model) : Yes (asgn r) (seeds 6252) :=
  moveClause r 6252 (sparseMask 0xce0f41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1959 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6253 (r : Model) : Yes (asgn r) (seeds 6253) :=
  moveClause r 6253 (sparseMask 0x19d0f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1960 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6254 (r : Model) : Yes (asgn r) (seeds 6254) :=
  moveClause r 6254 (sparseMask 0x1c0f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1960 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6255 (r : Model) : Yes (asgn r) (seeds 6255) :=
  moveClause r 6255 (sparseMask 0xd20f43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1960 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6256 (r : Model) : Yes (asgn r) (seeds 6256) :=
  moveClause r 6256 (sparseMask 0x220f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1961 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6257 (r : Model) : Yes (asgn r) (seeds 6257) :=
  moveClause r 6257 (sparseMask 0xd60f45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1961 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6260 (r : Model) : Yes (asgn r) (seeds 6260) :=
  moveClause r 6260 (sparseMask 0x1fb024b05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 10 4 h0 h1 h2

theorem seed6262 (r : Model) : Yes (asgn r) (seeds 6262) :=
  moveClause r 6262 (sparseMask 0xa0f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1962 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6263 (r : Model) : Yes (asgn r) (seeds 6263) :=
  moveClause r 6263 (sparseMask 0x1000f47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1962 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed6264 (r : Model) : Yes (asgn r) (seeds 6264) :=
  moveClause r 6264 (sparseMask 0x100f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1963 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6265 (r : Model) : Yes (asgn r) (seeds 6265) :=
  moveClause r 6265 (sparseMask 0x1040f49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1963 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed6266 (r : Model) : Yes (asgn r) (seeds 6266) :=
  moveClause r 6266 (sparseMask 0x17d0f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1964 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6267 (r : Model) : Yes (asgn r) (seeds 6267) :=
  moveClause r 6267 (sparseMask 0x160f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1964 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6268 (r : Model) : Yes (asgn r) (seeds 6268) :=
  moveClause r 6268 (sparseMask 0x1080f4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1964 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6269 (r : Model) : Yes (asgn r) (seeds 6269) :=
  moveClause r 6269 (sparseMask 0x19d0f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1965 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6270 (r : Model) : Yes (asgn r) (seeds 6270) :=
  moveClause r 6270 (sparseMask 0x1c0f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1965 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6271 (r : Model) : Yes (asgn r) (seeds 6271) :=
  moveClause r 6271 (sparseMask 0x10c0f4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1965 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6272 (r : Model) : Yes (asgn r) (seeds 6272) :=
  moveClause r 6272 (sparseMask 0x1b70f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1966 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed6273 (r : Model) : Yes (asgn r) (seeds 6273) :=
  moveClause r 6273 (sparseMask 0x220f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1966 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6274 (r : Model) : Yes (asgn r) (seeds 6274) :=
  moveClause r 6274 (sparseMask 0x1100f4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1966 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6278 (r : Model) : Yes (asgn r) (seeds 6278) :=
  moveClause r 6278 (sparseMask 0x1570f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1967 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed6279 (r : Model) : Yes (asgn r) (seeds 6279) :=
  moveClause r 6279 (sparseMask 0x100f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1967 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6280 (r : Model) : Yes (asgn r) (seeds 6280) :=
  moveClause r 6280 (sparseMask 0x1320f51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1967 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6281 (r : Model) : Yes (asgn r) (seeds 6281) :=
  moveClause r 6281 (sparseMask 0x160f53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1968 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6282 (r : Model) : Yes (asgn r) (seeds 6282) :=
  moveClause r 6282 (sparseMask 0x1c0f55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1969 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6283 (r : Model) : Yes (asgn r) (seeds 6283) :=
  moveClause r 6283 (sparseMask 0x220f57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1970 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6286 (r : Model) : Yes (asgn r) (seeds 6286) :=
  moveClause r 6286 (sparseMask 0x1fb0283079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 10 6 h0 h1 h2

theorem seed6288 (r : Model) : Yes (asgn r) (seeds 6288) :=
  moveClause r 6288 (sparseMask 0x160f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1971 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6289 (r : Model) : Yes (asgn r) (seeds 6289) :=
  moveClause r 6289 (sparseMask 0x15e0f59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1971 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6290 (r : Model) : Yes (asgn r) (seeds 6290) :=
  moveClause r 6290 (sparseMask 0x19d0f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1972 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6291 (r : Model) : Yes (asgn r) (seeds 6291) :=
  moveClause r 6291 (sparseMask 0x1c0f5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1972 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6292 (r : Model) : Yes (asgn r) (seeds 6292) :=
  moveClause r 6292 (sparseMask 0x220f5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1973 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6293 (r : Model) : Yes (asgn r) (seeds 6293) :=
  moveClause r 6293 (sparseMask 0x1660f5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1973 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6296 (r : Model) : Yes (asgn r) (seeds 6296) :=
  moveClause r 6296 (sparseMask 0x1fb029b0857) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 10 7 h0 h1 h2

theorem seed6298 (r : Model) : Yes (asgn r) (seeds 6298) :=
  moveClause r 6298 (sparseMask 0x19d0f5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1974 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6299 (r : Model) : Yes (asgn r) (seeds 6299) :=
  moveClause r 6299 (sparseMask 0x1c0f5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1974 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
