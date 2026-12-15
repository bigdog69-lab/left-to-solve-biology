import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5940 (r : Model) : Yes (asgn r) (seeds 5940) :=
  moveClause r 5940 (sparseMask 0x1e3024b059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 6 4 h0 h1 h2

theorem seed5942 (r : Model) : Yes (asgn r) (seeds 5942) :=
  moveClause r 5942 (sparseMask 0x11b0e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1842 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed5943 (r : Model) : Yes (asgn r) (seeds 5943) :=
  moveClause r 5943 (sparseMask 0xa0e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1842 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed5944 (r : Model) : Yes (asgn r) (seeds 5944) :=
  moveClause r 5944 (sparseMask 0x1000e57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1842 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed5945 (r : Model) : Yes (asgn r) (seeds 5945) :=
  moveClause r 5945 (sparseMask 0x1080e59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1843 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed5946 (r : Model) : Yes (asgn r) (seeds 5946) :=
  moveClause r 5946 (sparseMask 0x1c0e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1844 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5947 (r : Model) : Yes (asgn r) (seeds 5947) :=
  moveClause r 5947 (sparseMask 0x10c0e5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1844 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed5948 (r : Model) : Yes (asgn r) (seeds 5948) :=
  moveClause r 5948 (sparseMask 0x1530e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1845 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed5949 (r : Model) : Yes (asgn r) (seeds 5949) :=
  moveClause r 5949 (sparseMask 0x220e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1845 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5950 (r : Model) : Yes (asgn r) (seeds 5950) :=
  moveClause r 5950 (sparseMask 0x1100e5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1845 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed5951 (r : Model) : Yes (asgn r) (seeds 5951) :=
  moveClause r 5951 (sparseMask 0x1570e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1846 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed5952 (r : Model) : Yes (asgn r) (seeds 5952) :=
  moveClause r 5952 (sparseMask 0x1140e5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1846 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed5955 (r : Model) : Yes (asgn r) (seeds 5955) :=
  moveClause r 5955 (sparseMask 0x1e302690687) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 6 5 h0 h1 h2

theorem seed5957 (r : Model) : Yes (asgn r) (seeds 5957) :=
  moveClause r 5957 (sparseMask 0x1360e61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1847 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed5958 (r : Model) : Yes (asgn r) (seeds 5958) :=
  moveClause r 5958 (sparseMask 0x1c0e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1848 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5959 (r : Model) : Yes (asgn r) (seeds 5959) :=
  moveClause r 5959 (sparseMask 0x13a0e63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1848 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed5960 (r : Model) : Yes (asgn r) (seeds 5960) :=
  moveClause r 5960 (sparseMask 0x220e65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1849 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5961 (r : Model) : Yes (asgn r) (seeds 5961) :=
  moveClause r 5961 (sparseMask 0x13e0e65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1849 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed5962 (r : Model) : Yes (asgn r) (seeds 5962) :=
  moveClause r 5962 (sparseMask 0x280e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1850 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5963 (r : Model) : Yes (asgn r) (seeds 5963) :=
  moveClause r 5963 (sparseMask 0x1420e67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1850 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed5966 (r : Model) : Yes (asgn r) (seeds 5966) :=
  moveClause r 5966 (sparseMask 0x1e3029b06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 6 7 h0 h1 h2

theorem seed5968 (r : Model) : Yes (asgn r) (seeds 5968) :=
  moveClause r 5968 (sparseMask 0x1840e69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1851 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5969 (r : Model) : Yes (asgn r) (seeds 5969) :=
  moveClause r 5969 (sparseMask 0x220e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1852 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5970 (r : Model) : Yes (asgn r) (seeds 5970) :=
  moveClause r 5970 (sparseMask 0x1880e6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1852 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5971 (r : Model) : Yes (asgn r) (seeds 5971) :=
  moveClause r 5971 (sparseMask 0x280e6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1853 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5972 (r : Model) : Yes (asgn r) (seeds 5972) :=
  moveClause r 5972 (sparseMask 0x18c0e6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1853 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5975 (r : Model) : Yes (asgn r) (seeds 5975) :=
  moveClause r 5975 (sparseMask 0x1e302b106f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 6 8 h0 h1 h2

theorem seed5977 (r : Model) : Yes (asgn r) (seeds 5977) :=
  moveClause r 5977 (sparseMask 0x220e6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1854 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5978 (r : Model) : Yes (asgn r) (seeds 5978) :=
  moveClause r 5978 (sparseMask 0x280e71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1855 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5981 (r : Model) : Yes (asgn r) (seeds 5981) :=
  moveClause r 5981 (sparseMask 0x1e302c506f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.triangle 1 6 9 h0 h1 h2

theorem seed5983 (r : Model) : Yes (asgn r) (seeds 5983) :=
  moveClause r 5983 (sparseMask 0x280e73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1856 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5990 (r : Model) : Yes (asgn r) (seeds 5990) :=
  moveClause r 5990 (sparseMask 0x80e75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1857 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed5991 (r : Model) : Yes (asgn r) (seeds 5991) :=
  moveClause r 5991 (sparseMask 0xe0e77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1858 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed5992 (r : Model) : Yes (asgn r) (seeds 5992) :=
  moveClause r 5992 (sparseMask 0x1750e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1859 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed5993 (r : Model) : Yes (asgn r) (seeds 5993) :=
  moveClause r 5993 (sparseMask 0x1a0e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1859 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5994 (r : Model) : Yes (asgn r) (seeds 5994) :=
  moveClause r 5994 (sparseMask 0x1c0e79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1859 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5995 (r : Model) : Yes (asgn r) (seeds 5995) :=
  moveClause r 5995 (sparseMask 0x1790e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1860 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed5996 (r : Model) : Yes (asgn r) (seeds 5996) :=
  moveClause r 5996 (sparseMask 0x200e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1860 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5997 (r : Model) : Yes (asgn r) (seeds 5997) :=
  moveClause r 5997 (sparseMask 0x220e7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1860 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5998 (r : Model) : Yes (asgn r) (seeds 5998) :=
  moveClause r 5998 (sparseMask 0x17d0e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1861 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed5999 (r : Model) : Yes (asgn r) (seeds 5999) :=
  moveClause r 5999 (sparseMask 0x260e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1861 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6000 (r : Model) : Yes (asgn r) (seeds 6000) :=
  moveClause r 6000 (sparseMask 0x280e7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1861 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed6003 (r : Model) : Yes (asgn r) (seeds 6003) :=
  moveClause r 6003 (sparseMask 0x8c0e7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1862 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed6004 (r : Model) : Yes (asgn r) (seeds 6004) :=
  moveClause r 6004 (sparseMask 0x900e81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1863 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed6005 (r : Model) : Yes (asgn r) (seeds 6005) :=
  moveClause r 6005 (sparseMask 0x1750e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1864 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed6006 (r : Model) : Yes (asgn r) (seeds 6006) :=
  moveClause r 6006 (sparseMask 0x1c0e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1864 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6007 (r : Model) : Yes (asgn r) (seeds 6007) :=
  moveClause r 6007 (sparseMask 0x980e83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1864 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed6008 (r : Model) : Yes (asgn r) (seeds 6008) :=
  moveClause r 6008 (sparseMask 0x1790e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1865 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6009 (r : Model) : Yes (asgn r) (seeds 6009) :=
  moveClause r 6009 (sparseMask 0x220e85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1865 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6010 (r : Model) : Yes (asgn r) (seeds 6010) :=
  moveClause r 6010 (sparseMask 0x17d0e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1866 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6011 (r : Model) : Yes (asgn r) (seeds 6011) :=
  moveClause r 6011 (sparseMask 0x280e87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1866 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6014 (r : Model) : Yes (asgn r) (seeds 6014) :=
  moveClause r 6014 (sparseMask 0x1e9022904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 7 3 h0 h1 h2

theorem seed6016 (r : Model) : Yes (asgn r) (seeds 6016) :=
  moveClause r 6016 (sparseMask 0xa0e89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1867 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6017 (r : Model) : Yes (asgn r) (seeds 6017) :=
  moveClause r 6017 (sparseMask 0x100e8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1868 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6018 (r : Model) : Yes (asgn r) (seeds 6018) :=
  moveClause r 6018 (sparseMask 0xd20e8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1869 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6019 (r : Model) : Yes (asgn r) (seeds 6019) :=
  moveClause r 6019 (sparseMask 0xd60e8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1870 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6020 (r : Model) : Yes (asgn r) (seeds 6020) :=
  moveClause r 6020 (sparseMask 0xda0e91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1871 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6023 (r : Model) : Yes (asgn r) (seeds 6023) :=
  moveClause r 6023 (sparseMask 0x1e9024b05b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 7 4 h0 h1 h2

theorem seed6025 (r : Model) : Yes (asgn r) (seeds 6025) :=
  moveClause r 6025 (sparseMask 0x11f0e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1872 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed6026 (r : Model) : Yes (asgn r) (seeds 6026) :=
  moveClause r 6026 (sparseMask 0xa0e93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1872 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6027 (r : Model) : Yes (asgn r) (seeds 6027) :=
  moveClause r 6027 (sparseMask 0x14b0e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1873 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed6028 (r : Model) : Yes (asgn r) (seeds 6028) :=
  moveClause r 6028 (sparseMask 0x100e95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1873 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6029 (r : Model) : Yes (asgn r) (seeds 6029) :=
  moveClause r 6029 (sparseMask 0x1c0e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1874 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6030 (r : Model) : Yes (asgn r) (seeds 6030) :=
  moveClause r 6030 (sparseMask 0x10c0e97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1874 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6031 (r : Model) : Yes (asgn r) (seeds 6031) :=
  moveClause r 6031 (sparseMask 0x220e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1875 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6032 (r : Model) : Yes (asgn r) (seeds 6032) :=
  moveClause r 6032 (sparseMask 0x1100e99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1875 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6033 (r : Model) : Yes (asgn r) (seeds 6033) :=
  moveClause r 6033 (sparseMask 0x280e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1876 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6034 (r : Model) : Yes (asgn r) (seeds 6034) :=
  moveClause r 6034 (sparseMask 0x1140e9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1876 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6037 (r : Model) : Yes (asgn r) (seeds 6037) :=
  moveClause r 6037 (sparseMask 0x1e90269069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 7 5 h0 h1 h2

theorem seed6039 (r : Model) : Yes (asgn r) (seeds 6039) :=
  moveClause r 6039 (sparseMask 0x1320e9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1877 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6040 (r : Model) : Yes (asgn r) (seeds 6040) :=
  moveClause r 6040 (sparseMask 0x1c0e9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1878 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6041 (r : Model) : Yes (asgn r) (seeds 6041) :=
  moveClause r 6041 (sparseMask 0x1790ea1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1879 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6042 (r : Model) : Yes (asgn r) (seeds 6042) :=
  moveClause r 6042 (sparseMask 0x280ea3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1880 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6045 (r : Model) : Yes (asgn r) (seeds 6045) :=
  moveClause r 6045 (sparseMask 0x1e902830771) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 7 6 h0 h1 h2

theorem seed6047 (r : Model) : Yes (asgn r) (seeds 6047) :=
  moveClause r 6047 (sparseMask 0x1c0ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1881 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed6048 (r : Model) : Yes (asgn r) (seeds 6048) :=
  moveClause r 6048 (sparseMask 0x1620ea5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1881 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6049 (r : Model) : Yes (asgn r) (seeds 6049) :=
  moveClause r 6049 (sparseMask 0x1790ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1882 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6050 (r : Model) : Yes (asgn r) (seeds 6050) :=
  moveClause r 6050 (sparseMask 0x220ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1882 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6051 (r : Model) : Yes (asgn r) (seeds 6051) :=
  moveClause r 6051 (sparseMask 0x1660ea7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1882 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6052 (r : Model) : Yes (asgn r) (seeds 6052) :=
  moveClause r 6052 (sparseMask 0x17d0ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1883 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6053 (r : Model) : Yes (asgn r) (seeds 6053) :=
  moveClause r 6053 (sparseMask 0x280ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1883 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6054 (r : Model) : Yes (asgn r) (seeds 6054) :=
  moveClause r 6054 (sparseMask 0x16a0ea9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1883 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6057 (r : Model) : Yes (asgn r) (seeds 6057) :=
  moveClause r 6057 (sparseMask 0x1e902b107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 7 8 h0 h1 h2

theorem seed6059 (r : Model) : Yes (asgn r) (seeds 6059) :=
  moveClause r 6059 (sparseMask 0x1790eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1884 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed6060 (r : Model) : Yes (asgn r) (seeds 6060) :=
  moveClause r 6060 (sparseMask 0x220eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1884 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6061 (r : Model) : Yes (asgn r) (seeds 6061) :=
  moveClause r 6061 (sparseMask 0x1a40eab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1884 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6062 (r : Model) : Yes (asgn r) (seeds 6062) :=
  moveClause r 6062 (sparseMask 0x17d0ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq1885 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6063 (r : Model) : Yes (asgn r) (seeds 6063) :=
  moveClause r 6063 (sparseMask 0x280ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq1885 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6064 (r : Model) : Yes (asgn r) (seeds 6064) :=
  moveClause r 6064 (sparseMask 0x1a80ead) (by decide +kernel) fun h =>
  let h0 := neg h (eq1885 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6067 (r : Model) : Yes (asgn r) (seeds 6067) :=
  moveClause r 6067 (sparseMask 0x1e902c507bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.triangle 1 7 9 h0 h1 h2

theorem seed6069 (r : Model) : Yes (asgn r) (seeds 6069) :=
  moveClause r 6069 (sparseMask 0x17d0eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1886 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed6070 (r : Model) : Yes (asgn r) (seeds 6070) :=
  moveClause r 6070 (sparseMask 0x280eaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1886 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6073 (r : Model) : Yes (asgn r) (seeds 6073) :=
  moveClause r 6073 (sparseMask 0x1e902d507c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 7 10 h0 h1 h2

theorem seed6078 (r : Model) : Yes (asgn r) (seeds 6078) :=
  moveClause r 6078 (sparseMask 0x80eb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1887 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6079 (r : Model) : Yes (asgn r) (seeds 6079) :=
  moveClause r 6079 (sparseMask 0xe0eb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1888 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6080 (r : Model) : Yes (asgn r) (seeds 6080) :=
  moveClause r 6080 (sparseMask 0x140eb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1889 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6081 (r : Model) : Yes (asgn r) (seeds 6081) :=
  moveClause r 6081 (sparseMask 0x200eb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1890 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6082 (r : Model) : Yes (asgn r) (seeds 6082) :=
  moveClause r 6082 (sparseMask 0x220eb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1890 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed6083 (r : Model) : Yes (asgn r) (seeds 6083) :=
  moveClause r 6083 (sparseMask 0x19d0eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1891 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6084 (r : Model) : Yes (asgn r) (seeds 6084) :=
  moveClause r 6084 (sparseMask 0x260eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1891 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6085 (r : Model) : Yes (asgn r) (seeds 6085) :=
  moveClause r 6085 (sparseMask 0x280eb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1891 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed6088 (r : Model) : Yes (asgn r) (seeds 6088) :=
  moveClause r 6088 (sparseMask 0x8c0ebb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1892 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed6089 (r : Model) : Yes (asgn r) (seeds 6089) :=
  moveClause r 6089 (sparseMask 0x900ebd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1893 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed6090 (r : Model) : Yes (asgn r) (seeds 6090) :=
  moveClause r 6090 (sparseMask 0x940ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1894 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed6091 (r : Model) : Yes (asgn r) (seeds 6091) :=
  moveClause r 6091 (sparseMask 0x1990ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1895 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed6092 (r : Model) : Yes (asgn r) (seeds 6092) :=
  moveClause r 6092 (sparseMask 0x9c0ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1895 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed6093 (r : Model) : Yes (asgn r) (seeds 6093) :=
  moveClause r 6093 (sparseMask 0x19d0ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1896 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed6094 (r : Model) : Yes (asgn r) (seeds 6094) :=
  moveClause r 6094 (sparseMask 0x280ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1896 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6095 (r : Model) : Yes (asgn r) (seeds 6095) :=
  moveClause r 6095 (sparseMask 0xa00ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1896 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed6098 (r : Model) : Yes (asgn r) (seeds 6098) :=
  moveClause r 6098 (sparseMask 0x1ef022904c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 8 3 h0 h1 h2

theorem seed6100 (r : Model) : Yes (asgn r) (seeds 6100) :=
  moveClause r 6100 (sparseMask 0x1230ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1897 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed6101 (r : Model) : Yes (asgn r) (seeds 6101) :=
  moveClause r 6101 (sparseMask 0xc60ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1897 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6102 (r : Model) : Yes (asgn r) (seeds 6102) :=
  moveClause r 6102 (sparseMask 0x100ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1898 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6103 (r : Model) : Yes (asgn r) (seeds 6103) :=
  moveClause r 6103 (sparseMask 0x160ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1899 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6104 (r : Model) : Yes (asgn r) (seeds 6104) :=
  moveClause r 6104 (sparseMask 0xd60ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1900 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6105 (r : Model) : Yes (asgn r) (seeds 6105) :=
  moveClause r 6105 (sparseMask 0xda0ecd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1901 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6109 (r : Model) : Yes (asgn r) (seeds 6109) :=
  moveClause r 6109 (sparseMask 0xa0ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1902 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2.1

theorem seed6110 (r : Model) : Yes (asgn r) (seeds 6110) :=
  moveClause r 6110 (sparseMask 0x100ed1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1903 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed6111 (r : Model) : Yes (asgn r) (seeds 6111) :=
  moveClause r 6111 (sparseMask 0x160ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1904 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed6112 (r : Model) : Yes (asgn r) (seeds 6112) :=
  moveClause r 6112 (sparseMask 0x1080ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1904 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6113 (r : Model) : Yes (asgn r) (seeds 6113) :=
  moveClause r 6113 (sparseMask 0x1990ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1905 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed6114 (r : Model) : Yes (asgn r) (seeds 6114) :=
  moveClause r 6114 (sparseMask 0x1100ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1905 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6115 (r : Model) : Yes (asgn r) (seeds 6115) :=
  moveClause r 6115 (sparseMask 0x280ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1906 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed6116 (r : Model) : Yes (asgn r) (seeds 6116) :=
  moveClause r 6116 (sparseMask 0x1140ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1906 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6119 (r : Model) : Yes (asgn r) (seeds 6119) :=
  moveClause r 6119 (sparseMask 0x1ef026906b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.triangle 1 8 5 h0 h1 h2

end ElevenFiveSAT
