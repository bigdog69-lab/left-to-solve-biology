import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed2160 (r : Model) : Yes (asgn r) (seeds 2160) :=
  moveClause r 2160 (sparseMask 0x103015705f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq762 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2161 (r : Model) : Yes (asgn r) (seeds 2161) :=
  moveClause r 2161 (sparseMask 0x10805f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq763 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2162 (r : Model) : Yes (asgn r) (seeds 2162) :=
  moveClause r 2162 (sparseMask 0x17e05f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq763 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2163 (r : Model) : Yes (asgn r) (seeds 2163) :=
  moveClause r 2163 (sparseMask 0x107017d05f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq763 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2164 (r : Model) : Yes (asgn r) (seeds 2164) :=
  moveClause r 2164 (sparseMask 0x10c05f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq764 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2165 (r : Model) : Yes (asgn r) (seeds 2165) :=
  moveClause r 2165 (sparseMask 0x19e05f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq764 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2166 (r : Model) : Yes (asgn r) (seeds 2166) :=
  moveClause r 2166 (sparseMask 0x10b019d05f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq764 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2167 (r : Model) : Yes (asgn r) (seeds 2167) :=
  moveClause r 2167 (sparseMask 0x11005f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq765 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2168 (r : Model) : Yes (asgn r) (seeds 2168) :=
  moveClause r 2168 (sparseMask 0x1b805f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq765 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2169 (r : Model) : Yes (asgn r) (seeds 2169) :=
  moveClause r 2169 (sparseMask 0x10f01b705f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq765 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2170 (r : Model) : Yes (asgn r) (seeds 2170) :=
  moveClause r 2170 (sparseMask 0x5f705f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq766 r) rfl
  let h1 := neg h (eq765 r) rfl
  h0.1 h1

theorem seed2171 (r : Model) : Yes (asgn r) (seeds 2171) :=
  moveClause r 2171 (sparseMask 0x5f505f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq766 r) rfl
  let h1 := neg h (eq764 r) rfl
  h0.2.1 h1

theorem seed2172 (r : Model) : Yes (asgn r) (seeds 2172) :=
  moveClause r 2172 (sparseMask 0x5f305f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq766 r) rfl
  let h1 := neg h (eq763 r) rfl
  h0.2.2.1 h1

theorem seed2173 (r : Model) : Yes (asgn r) (seeds 2173) :=
  moveClause r 2173 (sparseMask 0x5f105f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq766 r) rfl
  let h1 := neg h (eq762 r) rfl
  h0.2.2.2.1 h1

theorem seed2174 (r : Model) : Yes (asgn r) (seeds 2174) :=
  moveClause r 2174 (sparseMask 0x5ef05f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq766 r) rfl
  let h1 := neg h (eq761 r) rfl
  h0.2.2.2.2 h1

theorem seed2175 (r : Model) : Yes (asgn r) (seeds 2175) :=
  moveClause r 2175 (sparseMask 0x5f005f205f405f605f805fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq766 r) rfl
  let h1 := pos h (eq765 r) rfl
  let h2 := pos h (eq764 r) rfl
  let h3 := pos h (eq763 r) rfl
  let h4 := pos h (eq762 r) rfl
  let h5 := pos h (eq761 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2176 (r : Model) : Yes (asgn r) (seeds 2176) :=
  moveClause r 2176 (sparseMask 0x52505fa) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := pos h (eq766 r) rfl
  h1 ⟨(fun x : q765 r => r.q.forward 4 10 9 h0 x.1 x.2),(fun x : q764 r => r.q.forward 4 10 8 h0 x.1 x.2),(fun x : q763 r => r.q.forward 4 10 7 h0 x.1 x.2),(fun x : q762 r => r.q.forward 4 10 6 h0 x.1 x.2),(fun x : q761 r => r.q.forward 4 10 5 h0 x.1 x.2)⟩

theorem seed2177 (r : Model) : Yes (asgn r) (seeds 2177) :=
  moveClause r 2177 (sparseMask 0x300119) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 (swap r 5 0 (r.q.sub 5 0 h0))

theorem seed2178 (r : Model) : Yes (asgn r) (seeds 2178) :=
  moveClause r 2178 (sparseMask 0x310119) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq26 r) rfl
  r.q.asymm 5 0 h0 h1

theorem seed2179 (r : Model) : Yes (asgn r) (seeds 2179) :=
  moveClause r 2179 0x400000000040 (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq25 r) rfl
  r.q.gap 5 0 h0 (swap r 0 5 h1)

theorem seed2180 (r : Model) : Yes (asgn r) (seeds 2180) :=
  moveClause r 2180 (sparseMask 0x3a05fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq767 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.1

theorem seed2181 (r : Model) : Yes (asgn r) (seeds 2181) :=
  moveClause r 2181 (sparseMask 0x13205fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq767 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed2182 (r : Model) : Yes (asgn r) (seeds 2182) :=
  moveClause r 2182 (sparseMask 0x39013105fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq767 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2183 (r : Model) : Yes (asgn r) (seeds 2183) :=
  moveClause r 2183 (sparseMask 0x4405fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq768 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.1

theorem seed2184 (r : Model) : Yes (asgn r) (seeds 2184) :=
  moveClause r 2184 (sparseMask 0x13605fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq768 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed2185 (r : Model) : Yes (asgn r) (seeds 2185) :=
  moveClause r 2185 (sparseMask 0x43013505fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq768 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2186 (r : Model) : Yes (asgn r) (seeds 2186) :=
  moveClause r 2186 (sparseMask 0x4e05ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq769 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed2187 (r : Model) : Yes (asgn r) (seeds 2187) :=
  moveClause r 2187 (sparseMask 0x13a05ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq769 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed2188 (r : Model) : Yes (asgn r) (seeds 2188) :=
  moveClause r 2188 (sparseMask 0x4d01390600) (by decide +kernel) fun h =>
  let h0 := pos h (eq769 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2189 (r : Model) : Yes (asgn r) (seeds 2189) :=
  moveClause r 2189 (sparseMask 0x580601) (by decide +kernel) fun h =>
  let h0 := neg h (eq770 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed2190 (r : Model) : Yes (asgn r) (seeds 2190) :=
  moveClause r 2190 (sparseMask 0x13e0601) (by decide +kernel) fun h =>
  let h0 := neg h (eq770 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed2191 (r : Model) : Yes (asgn r) (seeds 2191) :=
  moveClause r 2191 (sparseMask 0x57013d0602) (by decide +kernel) fun h =>
  let h0 := pos h (eq770 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2192 (r : Model) : Yes (asgn r) (seeds 2192) :=
  moveClause r 2192 (sparseMask 0x620603) (by decide +kernel) fun h =>
  let h0 := neg h (eq771 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed2193 (r : Model) : Yes (asgn r) (seeds 2193) :=
  moveClause r 2193 (sparseMask 0x1420603) (by decide +kernel) fun h =>
  let h0 := neg h (eq771 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed2194 (r : Model) : Yes (asgn r) (seeds 2194) :=
  moveClause r 2194 (sparseMask 0x6101410604) (by decide +kernel) fun h =>
  let h0 := pos h (eq771 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2195 (r : Model) : Yes (asgn r) (seeds 2195) :=
  moveClause r 2195 (sparseMask 0x6030605) (by decide +kernel) fun h =>
  let h0 := neg h (eq772 r) rfl
  let h1 := neg h (eq771 r) rfl
  h0.1 h1

theorem seed2196 (r : Model) : Yes (asgn r) (seeds 2196) :=
  moveClause r 2196 (sparseMask 0x6010605) (by decide +kernel) fun h =>
  let h0 := neg h (eq772 r) rfl
  let h1 := neg h (eq770 r) rfl
  h0.2.1 h1

theorem seed2197 (r : Model) : Yes (asgn r) (seeds 2197) :=
  moveClause r 2197 (sparseMask 0x5ff0605) (by decide +kernel) fun h =>
  let h0 := neg h (eq772 r) rfl
  let h1 := neg h (eq769 r) rfl
  h0.2.2.1 h1

theorem seed2198 (r : Model) : Yes (asgn r) (seeds 2198) :=
  moveClause r 2198 (sparseMask 0x5fd0605) (by decide +kernel) fun h =>
  let h0 := neg h (eq772 r) rfl
  let h1 := neg h (eq768 r) rfl
  h0.2.2.2.1 h1

theorem seed2199 (r : Model) : Yes (asgn r) (seeds 2199) :=
  moveClause r 2199 (sparseMask 0x5fb0605) (by decide +kernel) fun h =>
  let h0 := neg h (eq772 r) rfl
  let h1 := neg h (eq767 r) rfl
  h0.2.2.2.2 h1

theorem seed2200 (r : Model) : Yes (asgn r) (seeds 2200) :=
  moveClause r 2200 (sparseMask 0x5fc05fe0600060206040606) (by decide +kernel) fun h =>
  let h0 := pos h (eq772 r) rfl
  let h1 := pos h (eq771 r) rfl
  let h2 := pos h (eq770 r) rfl
  let h3 := pos h (eq769 r) rfl
  let h4 := pos h (eq768 r) rfl
  let h5 := pos h (eq767 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2201 (r : Model) : Yes (asgn r) (seeds 2201) :=
  moveClause r 2201 (sparseMask 0x1190606) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := pos h (eq772 r) rfl
  h1 ⟨(fun x : q771 r => r.q.forward 5 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q770 r => r.q.forward 5 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q769 r => r.q.forward 5 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q768 r => r.q.forward 5 0 7 h0 x.2 (swap r 0 7 x.1)),(fun x : q767 r => r.q.forward 5 0 6 h0 x.2 (swap r 0 6 x.1))⟩

theorem seed2202 (r : Model) : Yes (asgn r) (seeds 2202) :=
  moveClause r 2202 (sparseMask 0x6070609) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq773 r) rfl
  h0.1 h1

theorem seed2203 (r : Model) : Yes (asgn r) (seeds 2203) :=
  moveClause r 2203 (sparseMask 0x11c0609) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed2204 (r : Model) : Yes (asgn r) (seeds 2204) :=
  moveClause r 2204 (sparseMask 0x11b0608060a) (by decide +kernel) fun h =>
  let h0 := pos h (eq774 r) rfl
  let h1 := pos h (eq773 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2205 (r : Model) : Yes (asgn r) (seeds 2205) :=
  moveClause r 2205 (sparseMask 0xe060b) (by decide +kernel) fun h =>
  let h0 := neg h (eq775 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed2206 (r : Model) : Yes (asgn r) (seeds 2206) :=
  moveClause r 2206 (sparseMask 0x60a060b) (by decide +kernel) fun h =>
  let h0 := neg h (eq775 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.2

theorem seed2207 (r : Model) : Yes (asgn r) (seeds 2207) :=
  moveClause r 2207 (sparseMask 0xd0609060c) (by decide +kernel) fun h =>
  let h0 := pos h (eq775 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq774 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2208 (r : Model) : Yes (asgn r) (seeds 2208) :=
  moveClause r 2208 (sparseMask 0x60d060f) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq776 r) rfl
  h0.1 h1

theorem seed2209 (r : Model) : Yes (asgn r) (seeds 2209) :=
  moveClause r 2209 (sparseMask 0x120060f) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed2210 (r : Model) : Yes (asgn r) (seeds 2210) :=
  moveClause r 2210 (sparseMask 0x11f060e0610) (by decide +kernel) fun h =>
  let h0 := pos h (eq777 r) rfl
  let h1 := pos h (eq776 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2211 (r : Model) : Yes (asgn r) (seeds 2211) :=
  moveClause r 2211 (sparseMask 0x140611) (by decide +kernel) fun h =>
  let h0 := neg h (eq778 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed2212 (r : Model) : Yes (asgn r) (seeds 2212) :=
  moveClause r 2212 (sparseMask 0x6100611) (by decide +kernel) fun h =>
  let h0 := neg h (eq778 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2213 (r : Model) : Yes (asgn r) (seeds 2213) :=
  moveClause r 2213 (sparseMask 0x13060f0612) (by decide +kernel) fun h =>
  let h0 := pos h (eq778 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2214 (r : Model) : Yes (asgn r) (seeds 2214) :=
  moveClause r 2214 (sparseMask 0x6130615) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq779 r) rfl
  h0.1 h1

theorem seed2215 (r : Model) : Yes (asgn r) (seeds 2215) :=
  moveClause r 2215 (sparseMask 0x1240615) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed2216 (r : Model) : Yes (asgn r) (seeds 2216) :=
  moveClause r 2216 (sparseMask 0x12306140616) (by decide +kernel) fun h =>
  let h0 := pos h (eq780 r) rfl
  let h1 := pos h (eq779 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2217 (r : Model) : Yes (asgn r) (seeds 2217) :=
  moveClause r 2217 (sparseMask 0x1a0617) (by decide +kernel) fun h =>
  let h0 := neg h (eq781 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed2218 (r : Model) : Yes (asgn r) (seeds 2218) :=
  moveClause r 2218 (sparseMask 0x6160617) (by decide +kernel) fun h =>
  let h0 := neg h (eq781 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2219 (r : Model) : Yes (asgn r) (seeds 2219) :=
  moveClause r 2219 (sparseMask 0x1906150618) (by decide +kernel) fun h =>
  let h0 := pos h (eq781 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2220 (r : Model) : Yes (asgn r) (seeds 2220) :=
  moveClause r 2220 (sparseMask 0x619061b) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq782 r) rfl
  h0.1 h1

theorem seed2221 (r : Model) : Yes (asgn r) (seeds 2221) :=
  moveClause r 2221 (sparseMask 0x128061b) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed2222 (r : Model) : Yes (asgn r) (seeds 2222) :=
  moveClause r 2222 (sparseMask 0x127061a061c) (by decide +kernel) fun h =>
  let h0 := pos h (eq783 r) rfl
  let h1 := pos h (eq782 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2223 (r : Model) : Yes (asgn r) (seeds 2223) :=
  moveClause r 2223 (sparseMask 0x20061d) (by decide +kernel) fun h =>
  let h0 := neg h (eq784 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed2224 (r : Model) : Yes (asgn r) (seeds 2224) :=
  moveClause r 2224 (sparseMask 0x61c061d) (by decide +kernel) fun h =>
  let h0 := neg h (eq784 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2225 (r : Model) : Yes (asgn r) (seeds 2225) :=
  moveClause r 2225 (sparseMask 0x1f061b061e) (by decide +kernel) fun h =>
  let h0 := pos h (eq784 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2226 (r : Model) : Yes (asgn r) (seeds 2226) :=
  moveClause r 2226 (sparseMask 0x61f0621) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq785 r) rfl
  h0.1 h1

theorem seed2227 (r : Model) : Yes (asgn r) (seeds 2227) :=
  moveClause r 2227 (sparseMask 0x12c0621) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed2228 (r : Model) : Yes (asgn r) (seeds 2228) :=
  moveClause r 2228 (sparseMask 0x12b06200622) (by decide +kernel) fun h =>
  let h0 := pos h (eq786 r) rfl
  let h1 := pos h (eq785 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2229 (r : Model) : Yes (asgn r) (seeds 2229) :=
  moveClause r 2229 (sparseMask 0x260623) (by decide +kernel) fun h =>
  let h0 := neg h (eq787 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed2230 (r : Model) : Yes (asgn r) (seeds 2230) :=
  moveClause r 2230 (sparseMask 0x6220623) (by decide +kernel) fun h =>
  let h0 := neg h (eq787 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2231 (r : Model) : Yes (asgn r) (seeds 2231) :=
  moveClause r 2231 (sparseMask 0x2506210624) (by decide +kernel) fun h =>
  let h0 := pos h (eq787 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2232 (r : Model) : Yes (asgn r) (seeds 2232) :=
  moveClause r 2232 (sparseMask 0x6230625) (by decide +kernel) fun h =>
  let h0 := neg h (eq788 r) rfl
  let h1 := neg h (eq787 r) rfl
  h0.1 h1

theorem seed2233 (r : Model) : Yes (asgn r) (seeds 2233) :=
  moveClause r 2233 (sparseMask 0x61d0625) (by decide +kernel) fun h =>
  let h0 := neg h (eq788 r) rfl
  let h1 := neg h (eq784 r) rfl
  h0.2.1 h1

theorem seed2234 (r : Model) : Yes (asgn r) (seeds 2234) :=
  moveClause r 2234 (sparseMask 0x6170625) (by decide +kernel) fun h =>
  let h0 := neg h (eq788 r) rfl
  let h1 := neg h (eq781 r) rfl
  h0.2.2.1 h1

theorem seed2235 (r : Model) : Yes (asgn r) (seeds 2235) :=
  moveClause r 2235 (sparseMask 0x6110625) (by decide +kernel) fun h =>
  let h0 := neg h (eq788 r) rfl
  let h1 := neg h (eq778 r) rfl
  h0.2.2.2.1 h1

theorem seed2236 (r : Model) : Yes (asgn r) (seeds 2236) :=
  moveClause r 2236 (sparseMask 0x60b0625) (by decide +kernel) fun h =>
  let h0 := neg h (eq788 r) rfl
  let h1 := neg h (eq775 r) rfl
  h0.2.2.2.2 h1

theorem seed2237 (r : Model) : Yes (asgn r) (seeds 2237) :=
  moveClause r 2237 (sparseMask 0x60c06120618061e06240626) (by decide +kernel) fun h =>
  let h0 := pos h (eq788 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq781 r) rfl
  let h4 := pos h (eq778 r) rfl
  let h5 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2238 (r : Model) : Yes (asgn r) (seeds 2238) :=
  moveClause r 2238 (sparseMask 0x1190626) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := pos h (eq788 r) rfl
  h1 ⟨(fun x : q787 r => r.q.back 5 0 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q784 r => r.q.back 5 0 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q781 r => r.q.back 5 0 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q778 r => r.q.back 5 0 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩),(fun x : q775 r => r.q.back 5 0 6 h0 x.1 ⟨(swap r 5 6 x.2.2),x.2.1⟩)⟩

theorem seed2239 (r : Model) : Yes (asgn r) (seeds 2239) :=
  moveClause r 2239 (sparseMask 0xa0269) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 (swap r 5 1 (r.q.sub 5 1 h0))

theorem seed2240 (r : Model) : Yes (asgn r) (seeds 2240) :=
  moveClause r 2240 (sparseMask 0x1dd0269) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq240 r) rfl
  r.q.asymm 5 1 h0 h1

theorem seed2241 (r : Model) : Yes (asgn r) (seeds 2241) :=
  moveClause r 2241 0x100000000100 (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq6 r) rfl
  r.q.gap 5 1 h0 (swap r 1 5 h1)

theorem seed2242 (r : Model) : Yes (asgn r) (seeds 2242) :=
  moveClause r 2242 (sparseMask 0x100627) (by decide +kernel) fun h =>
  let h0 := neg h (eq789 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.1

theorem seed2243 (r : Model) : Yes (asgn r) (seeds 2243) :=
  moveClause r 2243 (sparseMask 0x1320627) (by decide +kernel) fun h =>
  let h0 := neg h (eq789 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed2244 (r : Model) : Yes (asgn r) (seeds 2244) :=
  moveClause r 2244 (sparseMask 0xf01310628) (by decide +kernel) fun h =>
  let h0 := pos h (eq789 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2245 (r : Model) : Yes (asgn r) (seeds 2245) :=
  moveClause r 2245 (sparseMask 0x160629) (by decide +kernel) fun h =>
  let h0 := neg h (eq790 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.1

theorem seed2246 (r : Model) : Yes (asgn r) (seeds 2246) :=
  moveClause r 2246 (sparseMask 0x1360629) (by decide +kernel) fun h =>
  let h0 := neg h (eq790 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed2247 (r : Model) : Yes (asgn r) (seeds 2247) :=
  moveClause r 2247 (sparseMask 0x150135062a) (by decide +kernel) fun h =>
  let h0 := pos h (eq790 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2248 (r : Model) : Yes (asgn r) (seeds 2248) :=
  moveClause r 2248 (sparseMask 0x1c062b) (by decide +kernel) fun h =>
  let h0 := neg h (eq791 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed2249 (r : Model) : Yes (asgn r) (seeds 2249) :=
  moveClause r 2249 (sparseMask 0x13a062b) (by decide +kernel) fun h =>
  let h0 := neg h (eq791 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed2250 (r : Model) : Yes (asgn r) (seeds 2250) :=
  moveClause r 2250 (sparseMask 0x1b0139062c) (by decide +kernel) fun h =>
  let h0 := pos h (eq791 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2251 (r : Model) : Yes (asgn r) (seeds 2251) :=
  moveClause r 2251 (sparseMask 0x22062d) (by decide +kernel) fun h =>
  let h0 := neg h (eq792 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed2252 (r : Model) : Yes (asgn r) (seeds 2252) :=
  moveClause r 2252 (sparseMask 0x13e062d) (by decide +kernel) fun h =>
  let h0 := neg h (eq792 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed2253 (r : Model) : Yes (asgn r) (seeds 2253) :=
  moveClause r 2253 (sparseMask 0x21013d062e) (by decide +kernel) fun h =>
  let h0 := pos h (eq792 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2254 (r : Model) : Yes (asgn r) (seeds 2254) :=
  moveClause r 2254 (sparseMask 0x28062f) (by decide +kernel) fun h =>
  let h0 := neg h (eq793 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed2255 (r : Model) : Yes (asgn r) (seeds 2255) :=
  moveClause r 2255 (sparseMask 0x142062f) (by decide +kernel) fun h =>
  let h0 := neg h (eq793 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed2256 (r : Model) : Yes (asgn r) (seeds 2256) :=
  moveClause r 2256 (sparseMask 0x2701410630) (by decide +kernel) fun h =>
  let h0 := pos h (eq793 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2257 (r : Model) : Yes (asgn r) (seeds 2257) :=
  moveClause r 2257 (sparseMask 0x62f0631) (by decide +kernel) fun h =>
  let h0 := neg h (eq794 r) rfl
  let h1 := neg h (eq793 r) rfl
  h0.1 h1

theorem seed2258 (r : Model) : Yes (asgn r) (seeds 2258) :=
  moveClause r 2258 (sparseMask 0x62d0631) (by decide +kernel) fun h =>
  let h0 := neg h (eq794 r) rfl
  let h1 := neg h (eq792 r) rfl
  h0.2.1 h1

theorem seed2259 (r : Model) : Yes (asgn r) (seeds 2259) :=
  moveClause r 2259 (sparseMask 0x62b0631) (by decide +kernel) fun h =>
  let h0 := neg h (eq794 r) rfl
  let h1 := neg h (eq791 r) rfl
  h0.2.2.1 h1

theorem seed2260 (r : Model) : Yes (asgn r) (seeds 2260) :=
  moveClause r 2260 (sparseMask 0x6290631) (by decide +kernel) fun h =>
  let h0 := neg h (eq794 r) rfl
  let h1 := neg h (eq790 r) rfl
  h0.2.2.2.1 h1

theorem seed2261 (r : Model) : Yes (asgn r) (seeds 2261) :=
  moveClause r 2261 (sparseMask 0x6270631) (by decide +kernel) fun h =>
  let h0 := neg h (eq794 r) rfl
  let h1 := neg h (eq789 r) rfl
  h0.2.2.2.2 h1

theorem seed2262 (r : Model) : Yes (asgn r) (seeds 2262) :=
  moveClause r 2262 (sparseMask 0x628062a062c062e06300632) (by decide +kernel) fun h =>
  let h0 := pos h (eq794 r) rfl
  let h1 := pos h (eq793 r) rfl
  let h2 := pos h (eq792 r) rfl
  let h3 := pos h (eq791 r) rfl
  let h4 := pos h (eq790 r) rfl
  let h5 := pos h (eq789 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2263 (r : Model) : Yes (asgn r) (seeds 2263) :=
  moveClause r 2263 (sparseMask 0x2690632) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := pos h (eq794 r) rfl
  h1 ⟨(fun x : q793 r => r.q.forward 5 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q792 r => r.q.forward 5 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q791 r => r.q.forward 5 1 8 h0 x.2 (swap r 1 8 x.1)),(fun x : q790 r => r.q.forward 5 1 7 h0 x.2 (swap r 1 7 x.1)),(fun x : q789 r => r.q.forward 5 1 6 h0 x.2 (swap r 1 6 x.1))⟩

theorem seed2264 (r : Model) : Yes (asgn r) (seeds 2264) :=
  moveClause r 2264 (sparseMask 0x380633) (by decide +kernel) fun h =>
  let h0 := neg h (eq795 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed2265 (r : Model) : Yes (asgn r) (seeds 2265) :=
  moveClause r 2265 (sparseMask 0x60a0633) (by decide +kernel) fun h =>
  let h0 := neg h (eq795 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.2

theorem seed2266 (r : Model) : Yes (asgn r) (seeds 2266) :=
  moveClause r 2266 (sparseMask 0x3706090634) (by decide +kernel) fun h =>
  let h0 := pos h (eq795 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq774 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2267 (r : Model) : Yes (asgn r) (seeds 2267) :=
  moveClause r 2267 (sparseMask 0x420635) (by decide +kernel) fun h =>
  let h0 := neg h (eq796 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed2268 (r : Model) : Yes (asgn r) (seeds 2268) :=
  moveClause r 2268 (sparseMask 0x6100635) (by decide +kernel) fun h =>
  let h0 := neg h (eq796 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2269 (r : Model) : Yes (asgn r) (seeds 2269) :=
  moveClause r 2269 (sparseMask 0x41060f0636) (by decide +kernel) fun h =>
  let h0 := pos h (eq796 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2270 (r : Model) : Yes (asgn r) (seeds 2270) :=
  moveClause r 2270 (sparseMask 0x4c0637) (by decide +kernel) fun h =>
  let h0 := neg h (eq797 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed2271 (r : Model) : Yes (asgn r) (seeds 2271) :=
  moveClause r 2271 (sparseMask 0x6160637) (by decide +kernel) fun h =>
  let h0 := neg h (eq797 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2272 (r : Model) : Yes (asgn r) (seeds 2272) :=
  moveClause r 2272 (sparseMask 0x4b06150638) (by decide +kernel) fun h =>
  let h0 := pos h (eq797 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2273 (r : Model) : Yes (asgn r) (seeds 2273) :=
  moveClause r 2273 (sparseMask 0x560639) (by decide +kernel) fun h =>
  let h0 := neg h (eq798 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed2274 (r : Model) : Yes (asgn r) (seeds 2274) :=
  moveClause r 2274 (sparseMask 0x61c0639) (by decide +kernel) fun h =>
  let h0 := neg h (eq798 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2275 (r : Model) : Yes (asgn r) (seeds 2275) :=
  moveClause r 2275 (sparseMask 0x55061b063a) (by decide +kernel) fun h =>
  let h0 := pos h (eq798 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2276 (r : Model) : Yes (asgn r) (seeds 2276) :=
  moveClause r 2276 (sparseMask 0x60063b) (by decide +kernel) fun h =>
  let h0 := neg h (eq799 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed2277 (r : Model) : Yes (asgn r) (seeds 2277) :=
  moveClause r 2277 (sparseMask 0x622063b) (by decide +kernel) fun h =>
  let h0 := neg h (eq799 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2278 (r : Model) : Yes (asgn r) (seeds 2278) :=
  moveClause r 2278 (sparseMask 0x5f0621063c) (by decide +kernel) fun h =>
  let h0 := pos h (eq799 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2279 (r : Model) : Yes (asgn r) (seeds 2279) :=
  moveClause r 2279 (sparseMask 0x63b063d) (by decide +kernel) fun h =>
  let h0 := neg h (eq800 r) rfl
  let h1 := neg h (eq799 r) rfl
  h0.1 h1

theorem seed2280 (r : Model) : Yes (asgn r) (seeds 2280) :=
  moveClause r 2280 (sparseMask 0x639063d) (by decide +kernel) fun h =>
  let h0 := neg h (eq800 r) rfl
  let h1 := neg h (eq798 r) rfl
  h0.2.1 h1

theorem seed2281 (r : Model) : Yes (asgn r) (seeds 2281) :=
  moveClause r 2281 (sparseMask 0x637063d) (by decide +kernel) fun h =>
  let h0 := neg h (eq800 r) rfl
  let h1 := neg h (eq797 r) rfl
  h0.2.2.1 h1

theorem seed2282 (r : Model) : Yes (asgn r) (seeds 2282) :=
  moveClause r 2282 (sparseMask 0x635063d) (by decide +kernel) fun h =>
  let h0 := neg h (eq800 r) rfl
  let h1 := neg h (eq796 r) rfl
  h0.2.2.2.1 h1

theorem seed2283 (r : Model) : Yes (asgn r) (seeds 2283) :=
  moveClause r 2283 (sparseMask 0x633063d) (by decide +kernel) fun h =>
  let h0 := neg h (eq800 r) rfl
  let h1 := neg h (eq795 r) rfl
  h0.2.2.2.2 h1

theorem seed2284 (r : Model) : Yes (asgn r) (seeds 2284) :=
  moveClause r 2284 (sparseMask 0x63406360638063a063c063e) (by decide +kernel) fun h =>
  let h0 := pos h (eq800 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq797 r) rfl
  let h4 := pos h (eq796 r) rfl
  let h5 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2285 (r : Model) : Yes (asgn r) (seeds 2285) :=
  moveClause r 2285 (sparseMask 0x269063e) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := pos h (eq800 r) rfl
  h1 ⟨(fun x : q799 r => r.q.back 5 1 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q798 r => r.q.back 5 1 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q797 r => r.q.back 5 1 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q796 r => r.q.back 5 1 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩),(fun x : q795 r => r.q.back 5 1 6 h0 x.1 ⟨(swap r 5 6 x.2.2),x.2.1⟩)⟩

theorem seed2286 (r : Model) : Yes (asgn r) (seeds 2286) :=
  moveClause r 2286 (sparseMask 0x720377) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 (swap r 5 2 (r.q.sub 5 2 h0))

theorem seed2287 (r : Model) : Yes (asgn r) (seeds 2287) :=
  moveClause r 2287 (sparseMask 0x2f10377) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := neg h (eq378 r) rfl
  r.q.asymm 5 2 h0 h1

theorem seed2288 (r : Model) : Yes (asgn r) (seeds 2288) :=
  moveClause r 2288 (sparseMask 0x71008b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq58 r) rfl
  r.q.gap 5 2 h0 (swap r 2 5 h1)

theorem seed2289 (r : Model) : Yes (asgn r) (seeds 2289) :=
  moveClause r 2289 (sparseMask 0x76063f) (by decide +kernel) fun h =>
  let h0 := neg h (eq801 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.1

theorem seed2290 (r : Model) : Yes (asgn r) (seeds 2290) :=
  moveClause r 2290 (sparseMask 0x132063f) (by decide +kernel) fun h =>
  let h0 := neg h (eq801 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed2291 (r : Model) : Yes (asgn r) (seeds 2291) :=
  moveClause r 2291 (sparseMask 0x7501310640) (by decide +kernel) fun h =>
  let h0 := pos h (eq801 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2292 (r : Model) : Yes (asgn r) (seeds 2292) :=
  moveClause r 2292 (sparseMask 0x7a0641) (by decide +kernel) fun h =>
  let h0 := neg h (eq802 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.1

theorem seed2293 (r : Model) : Yes (asgn r) (seeds 2293) :=
  moveClause r 2293 (sparseMask 0x1360641) (by decide +kernel) fun h =>
  let h0 := neg h (eq802 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed2294 (r : Model) : Yes (asgn r) (seeds 2294) :=
  moveClause r 2294 (sparseMask 0x7901350642) (by decide +kernel) fun h =>
  let h0 := pos h (eq802 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2295 (r : Model) : Yes (asgn r) (seeds 2295) :=
  moveClause r 2295 (sparseMask 0x7e0643) (by decide +kernel) fun h =>
  let h0 := neg h (eq803 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.1

theorem seed2296 (r : Model) : Yes (asgn r) (seeds 2296) :=
  moveClause r 2296 (sparseMask 0x13a0643) (by decide +kernel) fun h =>
  let h0 := neg h (eq803 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed2297 (r : Model) : Yes (asgn r) (seeds 2297) :=
  moveClause r 2297 (sparseMask 0x7d01390644) (by decide +kernel) fun h =>
  let h0 := pos h (eq803 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2298 (r : Model) : Yes (asgn r) (seeds 2298) :=
  moveClause r 2298 (sparseMask 0x820645) (by decide +kernel) fun h =>
  let h0 := neg h (eq804 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed2299 (r : Model) : Yes (asgn r) (seeds 2299) :=
  moveClause r 2299 (sparseMask 0x13e0645) (by decide +kernel) fun h =>
  let h0 := neg h (eq804 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed2300 (r : Model) : Yes (asgn r) (seeds 2300) :=
  moveClause r 2300 (sparseMask 0x81013d0646) (by decide +kernel) fun h =>
  let h0 := pos h (eq804 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2301 (r : Model) : Yes (asgn r) (seeds 2301) :=
  moveClause r 2301 (sparseMask 0x860647) (by decide +kernel) fun h =>
  let h0 := neg h (eq805 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed2302 (r : Model) : Yes (asgn r) (seeds 2302) :=
  moveClause r 2302 (sparseMask 0x1420647) (by decide +kernel) fun h =>
  let h0 := neg h (eq805 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed2303 (r : Model) : Yes (asgn r) (seeds 2303) :=
  moveClause r 2303 (sparseMask 0x8501410648) (by decide +kernel) fun h =>
  let h0 := pos h (eq805 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2304 (r : Model) : Yes (asgn r) (seeds 2304) :=
  moveClause r 2304 (sparseMask 0x6470649) (by decide +kernel) fun h =>
  let h0 := neg h (eq806 r) rfl
  let h1 := neg h (eq805 r) rfl
  h0.1 h1

theorem seed2305 (r : Model) : Yes (asgn r) (seeds 2305) :=
  moveClause r 2305 (sparseMask 0x6450649) (by decide +kernel) fun h =>
  let h0 := neg h (eq806 r) rfl
  let h1 := neg h (eq804 r) rfl
  h0.2.1 h1

theorem seed2306 (r : Model) : Yes (asgn r) (seeds 2306) :=
  moveClause r 2306 (sparseMask 0x6430649) (by decide +kernel) fun h =>
  let h0 := neg h (eq806 r) rfl
  let h1 := neg h (eq803 r) rfl
  h0.2.2.1 h1

theorem seed2307 (r : Model) : Yes (asgn r) (seeds 2307) :=
  moveClause r 2307 (sparseMask 0x6410649) (by decide +kernel) fun h =>
  let h0 := neg h (eq806 r) rfl
  let h1 := neg h (eq802 r) rfl
  h0.2.2.2.1 h1

theorem seed2308 (r : Model) : Yes (asgn r) (seeds 2308) :=
  moveClause r 2308 (sparseMask 0x63f0649) (by decide +kernel) fun h =>
  let h0 := neg h (eq806 r) rfl
  let h1 := neg h (eq801 r) rfl
  h0.2.2.2.2 h1

theorem seed2309 (r : Model) : Yes (asgn r) (seeds 2309) :=
  moveClause r 2309 (sparseMask 0x6400642064406460648064a) (by decide +kernel) fun h =>
  let h0 := pos h (eq806 r) rfl
  let h1 := pos h (eq805 r) rfl
  let h2 := pos h (eq804 r) rfl
  let h3 := pos h (eq803 r) rfl
  let h4 := pos h (eq802 r) rfl
  let h5 := pos h (eq801 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2310 (r : Model) : Yes (asgn r) (seeds 2310) :=
  moveClause r 2310 (sparseMask 0x377064a) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := pos h (eq806 r) rfl
  h1 ⟨(fun x : q805 r => r.q.forward 5 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q804 r => r.q.forward 5 2 9 h0 x.2 (swap r 2 9 x.1)),(fun x : q803 r => r.q.forward 5 2 8 h0 x.2 (swap r 2 8 x.1)),(fun x : q802 r => r.q.forward 5 2 7 h0 x.2 (swap r 2 7 x.1)),(fun x : q801 r => r.q.forward 5 2 6 h0 x.2 (swap r 2 6 x.1))⟩

theorem seed2311 (r : Model) : Yes (asgn r) (seeds 2311) :=
  moveClause r 2311 (sparseMask 0x90064b) (by decide +kernel) fun h =>
  let h0 := neg h (eq807 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed2312 (r : Model) : Yes (asgn r) (seeds 2312) :=
  moveClause r 2312 (sparseMask 0x60a064b) (by decide +kernel) fun h =>
  let h0 := neg h (eq807 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.2

theorem seed2313 (r : Model) : Yes (asgn r) (seeds 2313) :=
  moveClause r 2313 (sparseMask 0x8f0609064c) (by decide +kernel) fun h =>
  let h0 := pos h (eq807 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq774 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2314 (r : Model) : Yes (asgn r) (seeds 2314) :=
  moveClause r 2314 (sparseMask 0x94064d) (by decide +kernel) fun h =>
  let h0 := neg h (eq808 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed2315 (r : Model) : Yes (asgn r) (seeds 2315) :=
  moveClause r 2315 (sparseMask 0x610064d) (by decide +kernel) fun h =>
  let h0 := neg h (eq808 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2316 (r : Model) : Yes (asgn r) (seeds 2316) :=
  moveClause r 2316 (sparseMask 0x93060f064e) (by decide +kernel) fun h =>
  let h0 := pos h (eq808 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2317 (r : Model) : Yes (asgn r) (seeds 2317) :=
  moveClause r 2317 (sparseMask 0x98064f) (by decide +kernel) fun h =>
  let h0 := neg h (eq809 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed2318 (r : Model) : Yes (asgn r) (seeds 2318) :=
  moveClause r 2318 (sparseMask 0x616064f) (by decide +kernel) fun h =>
  let h0 := neg h (eq809 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2319 (r : Model) : Yes (asgn r) (seeds 2319) :=
  moveClause r 2319 (sparseMask 0x9706150650) (by decide +kernel) fun h =>
  let h0 := pos h (eq809 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2320 (r : Model) : Yes (asgn r) (seeds 2320) :=
  moveClause r 2320 (sparseMask 0x9c0651) (by decide +kernel) fun h =>
  let h0 := neg h (eq810 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed2321 (r : Model) : Yes (asgn r) (seeds 2321) :=
  moveClause r 2321 (sparseMask 0x61c0651) (by decide +kernel) fun h =>
  let h0 := neg h (eq810 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2322 (r : Model) : Yes (asgn r) (seeds 2322) :=
  moveClause r 2322 (sparseMask 0x9b061b0652) (by decide +kernel) fun h =>
  let h0 := pos h (eq810 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2323 (r : Model) : Yes (asgn r) (seeds 2323) :=
  moveClause r 2323 (sparseMask 0xa00653) (by decide +kernel) fun h =>
  let h0 := neg h (eq811 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed2324 (r : Model) : Yes (asgn r) (seeds 2324) :=
  moveClause r 2324 (sparseMask 0x6220653) (by decide +kernel) fun h =>
  let h0 := neg h (eq811 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2325 (r : Model) : Yes (asgn r) (seeds 2325) :=
  moveClause r 2325 (sparseMask 0x9f06210654) (by decide +kernel) fun h =>
  let h0 := pos h (eq811 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2326 (r : Model) : Yes (asgn r) (seeds 2326) :=
  moveClause r 2326 (sparseMask 0x6530655) (by decide +kernel) fun h =>
  let h0 := neg h (eq812 r) rfl
  let h1 := neg h (eq811 r) rfl
  h0.1 h1

theorem seed2327 (r : Model) : Yes (asgn r) (seeds 2327) :=
  moveClause r 2327 (sparseMask 0x6510655) (by decide +kernel) fun h =>
  let h0 := neg h (eq812 r) rfl
  let h1 := neg h (eq810 r) rfl
  h0.2.1 h1

theorem seed2328 (r : Model) : Yes (asgn r) (seeds 2328) :=
  moveClause r 2328 (sparseMask 0x64f0655) (by decide +kernel) fun h =>
  let h0 := neg h (eq812 r) rfl
  let h1 := neg h (eq809 r) rfl
  h0.2.2.1 h1

theorem seed2329 (r : Model) : Yes (asgn r) (seeds 2329) :=
  moveClause r 2329 (sparseMask 0x64d0655) (by decide +kernel) fun h =>
  let h0 := neg h (eq812 r) rfl
  let h1 := neg h (eq808 r) rfl
  h0.2.2.2.1 h1

theorem seed2330 (r : Model) : Yes (asgn r) (seeds 2330) :=
  moveClause r 2330 (sparseMask 0x64b0655) (by decide +kernel) fun h =>
  let h0 := neg h (eq812 r) rfl
  let h1 := neg h (eq807 r) rfl
  h0.2.2.2.2 h1

theorem seed2331 (r : Model) : Yes (asgn r) (seeds 2331) :=
  moveClause r 2331 (sparseMask 0x64c064e0650065206540656) (by decide +kernel) fun h =>
  let h0 := pos h (eq812 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq809 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2332 (r : Model) : Yes (asgn r) (seeds 2332) :=
  moveClause r 2332 (sparseMask 0x3770656) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := pos h (eq812 r) rfl
  h1 ⟨(fun x : q811 r => r.q.back 5 2 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q810 r => r.q.back 5 2 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q809 r => r.q.back 5 2 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q808 r => r.q.back 5 2 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩),(fun x : q807 r => r.q.back 5 2 6 h0 x.1 ⟨(swap r 5 6 x.2.2),x.2.1⟩)⟩

theorem seed2333 (r : Model) : Yes (asgn r) (seeds 2333) :=
  moveClause r 2333 (sparseMask 0xac047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 (swap r 5 3 (r.q.sub 5 3 h0))

theorem seed2334 (r : Model) : Yes (asgn r) (seeds 2334) :=
  moveClause r 2334 (sparseMask 0x3ff047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq513 r) rfl
  r.q.asymm 5 3 h0 h1

theorem seed2335 (r : Model) : Yes (asgn r) (seeds 2335) :=
  moveClause r 2335 (sparseMask 0xab00c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq87 r) rfl
  r.q.gap 5 3 h0 (swap r 3 5 h1)

theorem seed2336 (r : Model) : Yes (asgn r) (seeds 2336) :=
  moveClause r 2336 (sparseMask 0xb00657) (by decide +kernel) fun h =>
  let h0 := neg h (eq813 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.1

theorem seed2337 (r : Model) : Yes (asgn r) (seeds 2337) :=
  moveClause r 2337 (sparseMask 0x1320657) (by decide +kernel) fun h =>
  let h0 := neg h (eq813 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed2338 (r : Model) : Yes (asgn r) (seeds 2338) :=
  moveClause r 2338 (sparseMask 0xaf01310658) (by decide +kernel) fun h =>
  let h0 := pos h (eq813 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2339 (r : Model) : Yes (asgn r) (seeds 2339) :=
  moveClause r 2339 (sparseMask 0xb40659) (by decide +kernel) fun h =>
  let h0 := neg h (eq814 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.1

end ElevenFiveSAT
