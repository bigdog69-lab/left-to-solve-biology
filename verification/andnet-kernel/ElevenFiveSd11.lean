import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1980 (r : Model) : Yes (asgn r) (seeds 1980) :=
  moveClause r 1980 (sparseMask 0x12c058b) (by decide +kernel) fun h =>
  let h0 := neg h (eq711 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed1981 (r : Model) : Yes (asgn r) (seeds 1981) :=
  moveClause r 1981 (sparseMask 0x113012b058c) (by decide +kernel) fun h =>
  let h0 := pos h (eq711 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1982 (r : Model) : Yes (asgn r) (seeds 1982) :=
  moveClause r 1982 (sparseMask 0x58b058d) (by decide +kernel) fun h =>
  let h0 := neg h (eq712 r) rfl
  let h1 := neg h (eq711 r) rfl
  h0.1 h1

theorem seed1983 (r : Model) : Yes (asgn r) (seeds 1983) :=
  moveClause r 1983 (sparseMask 0x589058d) (by decide +kernel) fun h =>
  let h0 := neg h (eq712 r) rfl
  let h1 := neg h (eq710 r) rfl
  h0.2.1 h1

theorem seed1984 (r : Model) : Yes (asgn r) (seeds 1984) :=
  moveClause r 1984 (sparseMask 0x587058d) (by decide +kernel) fun h =>
  let h0 := neg h (eq712 r) rfl
  let h1 := neg h (eq709 r) rfl
  h0.2.2.1 h1

theorem seed1985 (r : Model) : Yes (asgn r) (seeds 1985) :=
  moveClause r 1985 (sparseMask 0x585058d) (by decide +kernel) fun h =>
  let h0 := neg h (eq712 r) rfl
  let h1 := neg h (eq708 r) rfl
  h0.2.2.2.1 h1

theorem seed1986 (r : Model) : Yes (asgn r) (seeds 1986) :=
  moveClause r 1986 (sparseMask 0x583058d) (by decide +kernel) fun h =>
  let h0 := neg h (eq712 r) rfl
  let h1 := neg h (eq707 r) rfl
  h0.2.2.2.2 h1

theorem seed1987 (r : Model) : Yes (asgn r) (seeds 1987) :=
  moveClause r 1987 (sparseMask 0x58405860588058a058c058e) (by decide +kernel) fun h =>
  let h0 := pos h (eq712 r) rfl
  let h1 := pos h (eq711 r) rfl
  let h2 := pos h (eq710 r) rfl
  let h3 := pos h (eq709 r) rfl
  let h4 := pos h (eq708 r) rfl
  let h5 := pos h (eq707 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1988 (r : Model) : Yes (asgn r) (seeds 1988) :=
  moveClause r 1988 (sparseMask 0x507058e) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := pos h (eq712 r) rfl
  h1 ⟨(fun x : q711 r => r.q.forward 4 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q710 r => r.q.forward 4 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q709 r => r.q.forward 4 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q708 r => r.q.forward 4 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q707 r => r.q.forward 4 5 6 h0 x.1 (swap r 5 6 x.2))⟩

theorem seed1989 (r : Model) : Yes (asgn r) (seeds 1989) :=
  moveClause r 1989 (sparseMask 0x132058f) (by decide +kernel) fun h =>
  let h0 := neg h (eq713 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed1990 (r : Model) : Yes (asgn r) (seeds 1990) :=
  moveClause r 1990 (sparseMask 0x510058f) (by decide +kernel) fun h =>
  let h0 := neg h (eq713 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.2

theorem seed1991 (r : Model) : Yes (asgn r) (seeds 1991) :=
  moveClause r 1991 (sparseMask 0x131050f0590) (by decide +kernel) fun h =>
  let h0 := pos h (eq713 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq649 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1992 (r : Model) : Yes (asgn r) (seeds 1992) :=
  moveClause r 1992 (sparseMask 0x1360591) (by decide +kernel) fun h =>
  let h0 := neg h (eq714 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed1993 (r : Model) : Yes (asgn r) (seeds 1993) :=
  moveClause r 1993 (sparseMask 0x5160591) (by decide +kernel) fun h =>
  let h0 := neg h (eq714 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed1994 (r : Model) : Yes (asgn r) (seeds 1994) :=
  moveClause r 1994 (sparseMask 0x13505150592) (by decide +kernel) fun h =>
  let h0 := pos h (eq714 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1995 (r : Model) : Yes (asgn r) (seeds 1995) :=
  moveClause r 1995 (sparseMask 0x13a0593) (by decide +kernel) fun h =>
  let h0 := neg h (eq715 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed1996 (r : Model) : Yes (asgn r) (seeds 1996) :=
  moveClause r 1996 (sparseMask 0x51c0593) (by decide +kernel) fun h =>
  let h0 := neg h (eq715 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed1997 (r : Model) : Yes (asgn r) (seeds 1997) :=
  moveClause r 1997 (sparseMask 0x139051b0594) (by decide +kernel) fun h =>
  let h0 := pos h (eq715 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1998 (r : Model) : Yes (asgn r) (seeds 1998) :=
  moveClause r 1998 (sparseMask 0x13e0595) (by decide +kernel) fun h =>
  let h0 := neg h (eq716 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed1999 (r : Model) : Yes (asgn r) (seeds 1999) :=
  moveClause r 1999 (sparseMask 0x5220595) (by decide +kernel) fun h =>
  let h0 := neg h (eq716 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed2000 (r : Model) : Yes (asgn r) (seeds 2000) :=
  moveClause r 2000 (sparseMask 0x13d05210596) (by decide +kernel) fun h =>
  let h0 := pos h (eq716 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2001 (r : Model) : Yes (asgn r) (seeds 2001) :=
  moveClause r 2001 (sparseMask 0x1420597) (by decide +kernel) fun h =>
  let h0 := neg h (eq717 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2002 (r : Model) : Yes (asgn r) (seeds 2002) :=
  moveClause r 2002 (sparseMask 0x5280597) (by decide +kernel) fun h =>
  let h0 := neg h (eq717 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed2003 (r : Model) : Yes (asgn r) (seeds 2003) :=
  moveClause r 2003 (sparseMask 0x14105270598) (by decide +kernel) fun h =>
  let h0 := pos h (eq717 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2004 (r : Model) : Yes (asgn r) (seeds 2004) :=
  moveClause r 2004 (sparseMask 0x5970599) (by decide +kernel) fun h =>
  let h0 := neg h (eq718 r) rfl
  let h1 := neg h (eq717 r) rfl
  h0.1 h1

theorem seed2005 (r : Model) : Yes (asgn r) (seeds 2005) :=
  moveClause r 2005 (sparseMask 0x5950599) (by decide +kernel) fun h =>
  let h0 := neg h (eq718 r) rfl
  let h1 := neg h (eq716 r) rfl
  h0.2.1 h1

theorem seed2006 (r : Model) : Yes (asgn r) (seeds 2006) :=
  moveClause r 2006 (sparseMask 0x5930599) (by decide +kernel) fun h =>
  let h0 := neg h (eq718 r) rfl
  let h1 := neg h (eq715 r) rfl
  h0.2.2.1 h1

theorem seed2007 (r : Model) : Yes (asgn r) (seeds 2007) :=
  moveClause r 2007 (sparseMask 0x5910599) (by decide +kernel) fun h =>
  let h0 := neg h (eq718 r) rfl
  let h1 := neg h (eq714 r) rfl
  h0.2.2.2.1 h1

theorem seed2008 (r : Model) : Yes (asgn r) (seeds 2008) :=
  moveClause r 2008 (sparseMask 0x58f0599) (by decide +kernel) fun h =>
  let h0 := neg h (eq718 r) rfl
  let h1 := neg h (eq713 r) rfl
  h0.2.2.2.2 h1

theorem seed2009 (r : Model) : Yes (asgn r) (seeds 2009) :=
  moveClause r 2009 (sparseMask 0x5900592059405960598059a) (by decide +kernel) fun h =>
  let h0 := pos h (eq718 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq715 r) rfl
  let h4 := pos h (eq714 r) rfl
  let h5 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2010 (r : Model) : Yes (asgn r) (seeds 2010) :=
  moveClause r 2010 (sparseMask 0x507059a) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := pos h (eq718 r) rfl
  h1 ⟨(fun x : q717 r => r.q.back 4 5 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q716 r => r.q.back 4 5 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q715 r => r.q.back 4 5 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q714 r => r.q.back 4 5 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩),(fun x : q713 r => r.q.back 4 5 6 h0 x.1 ⟨(swap r 4 6 x.2.2),x.2.1⟩)⟩

theorem seed2011 (r : Model) : Yes (asgn r) (seeds 2011) :=
  moveClause r 2011 (sparseMask 0xea050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 ((r.q.sub 4 6 h0))

theorem seed2012 (r : Model) : Yes (asgn r) (seeds 2012) :=
  moveClause r 2012 (sparseMask 0x50d059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq719 r) rfl
  r.q.asymm 4 6 h0 h1

theorem seed2013 (r : Model) : Yes (asgn r) (seeds 2013) :=
  moveClause r 2013 (sparseMask 0x100059d) (by decide +kernel) fun h =>
  let h0 := neg h (eq720 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2014 (r : Model) : Yes (asgn r) (seeds 2014) :=
  moveClause r 2014 (sparseMask 0x11c059d) (by decide +kernel) fun h =>
  let h0 := neg h (eq720 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed2015 (r : Model) : Yes (asgn r) (seeds 2015) :=
  moveClause r 2015 (sparseMask 0xff011b059e) (by decide +kernel) fun h =>
  let h0 := pos h (eq720 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2016 (r : Model) : Yes (asgn r) (seeds 2016) :=
  moveClause r 2016 (sparseMask 0x108059f) (by decide +kernel) fun h =>
  let h0 := neg h (eq721 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2017 (r : Model) : Yes (asgn r) (seeds 2017) :=
  moveClause r 2017 (sparseMask 0x14c059f) (by decide +kernel) fun h =>
  let h0 := neg h (eq721 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2018 (r : Model) : Yes (asgn r) (seeds 2018) :=
  moveClause r 2018 (sparseMask 0x107014b05a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq721 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2019 (r : Model) : Yes (asgn r) (seeds 2019) :=
  moveClause r 2019 (sparseMask 0x10c05a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq722 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2020 (r : Model) : Yes (asgn r) (seeds 2020) :=
  moveClause r 2020 (sparseMask 0x15005a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq722 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed2021 (r : Model) : Yes (asgn r) (seeds 2021) :=
  moveClause r 2021 (sparseMask 0x10b014f05a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq722 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2022 (r : Model) : Yes (asgn r) (seeds 2022) :=
  moveClause r 2022 (sparseMask 0x11005a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq723 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2023 (r : Model) : Yes (asgn r) (seeds 2023) :=
  moveClause r 2023 (sparseMask 0x15405a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq723 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed2024 (r : Model) : Yes (asgn r) (seeds 2024) :=
  moveClause r 2024 (sparseMask 0x10f015305a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq723 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2025 (r : Model) : Yes (asgn r) (seeds 2025) :=
  moveClause r 2025 (sparseMask 0x11405a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq724 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2026 (r : Model) : Yes (asgn r) (seeds 2026) :=
  moveClause r 2026 (sparseMask 0x15805a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq724 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed2027 (r : Model) : Yes (asgn r) (seeds 2027) :=
  moveClause r 2027 (sparseMask 0x113015705a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq724 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2028 (r : Model) : Yes (asgn r) (seeds 2028) :=
  moveClause r 2028 (sparseMask 0x5a505a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq725 r) rfl
  let h1 := neg h (eq724 r) rfl
  h0.1 h1

theorem seed2029 (r : Model) : Yes (asgn r) (seeds 2029) :=
  moveClause r 2029 (sparseMask 0x5a305a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq725 r) rfl
  let h1 := neg h (eq723 r) rfl
  h0.2.1 h1

theorem seed2030 (r : Model) : Yes (asgn r) (seeds 2030) :=
  moveClause r 2030 (sparseMask 0x5a105a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq725 r) rfl
  let h1 := neg h (eq722 r) rfl
  h0.2.2.1 h1

theorem seed2031 (r : Model) : Yes (asgn r) (seeds 2031) :=
  moveClause r 2031 (sparseMask 0x59f05a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq725 r) rfl
  let h1 := neg h (eq721 r) rfl
  h0.2.2.2.1 h1

theorem seed2032 (r : Model) : Yes (asgn r) (seeds 2032) :=
  moveClause r 2032 (sparseMask 0x59d05a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq725 r) rfl
  let h1 := neg h (eq720 r) rfl
  h0.2.2.2.2 h1

theorem seed2033 (r : Model) : Yes (asgn r) (seeds 2033) :=
  moveClause r 2033 (sparseMask 0x59e05a005a205a405a605a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq725 r) rfl
  let h1 := pos h (eq724 r) rfl
  let h2 := pos h (eq723 r) rfl
  let h3 := pos h (eq722 r) rfl
  let h4 := pos h (eq721 r) rfl
  let h5 := pos h (eq720 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2034 (r : Model) : Yes (asgn r) (seeds 2034) :=
  moveClause r 2034 (sparseMask 0x50d05a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := pos h (eq725 r) rfl
  h1 ⟨(fun x : q724 r => r.q.forward 4 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q723 r => r.q.forward 4 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q722 r => r.q.forward 4 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q721 r => r.q.forward 4 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q720 r => r.q.forward 4 6 5 h0 x.1 x.2)⟩

theorem seed2035 (r : Model) : Yes (asgn r) (seeds 2035) :=
  moveClause r 2035 (sparseMask 0x15e05a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq726 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed2036 (r : Model) : Yes (asgn r) (seeds 2036) :=
  moveClause r 2036 (sparseMask 0x51605a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq726 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed2037 (r : Model) : Yes (asgn r) (seeds 2037) :=
  moveClause r 2037 (sparseMask 0x15d051505aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq726 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2038 (r : Model) : Yes (asgn r) (seeds 2038) :=
  moveClause r 2038 (sparseMask 0x16205ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq727 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed2039 (r : Model) : Yes (asgn r) (seeds 2039) :=
  moveClause r 2039 (sparseMask 0x51c05ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq727 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed2040 (r : Model) : Yes (asgn r) (seeds 2040) :=
  moveClause r 2040 (sparseMask 0x161051b05ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq727 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2041 (r : Model) : Yes (asgn r) (seeds 2041) :=
  moveClause r 2041 (sparseMask 0x16605ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq728 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed2042 (r : Model) : Yes (asgn r) (seeds 2042) :=
  moveClause r 2042 (sparseMask 0x52205ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq728 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed2043 (r : Model) : Yes (asgn r) (seeds 2043) :=
  moveClause r 2043 (sparseMask 0x165052105ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq728 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2044 (r : Model) : Yes (asgn r) (seeds 2044) :=
  moveClause r 2044 (sparseMask 0x16a05af) (by decide +kernel) fun h =>
  let h0 := neg h (eq729 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed2045 (r : Model) : Yes (asgn r) (seeds 2045) :=
  moveClause r 2045 (sparseMask 0x52805af) (by decide +kernel) fun h =>
  let h0 := neg h (eq729 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed2046 (r : Model) : Yes (asgn r) (seeds 2046) :=
  moveClause r 2046 (sparseMask 0x169052705b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq729 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2047 (r : Model) : Yes (asgn r) (seeds 2047) :=
  moveClause r 2047 (sparseMask 0x5af05b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq730 r) rfl
  let h1 := neg h (eq729 r) rfl
  h0.1 h1

theorem seed2048 (r : Model) : Yes (asgn r) (seeds 2048) :=
  moveClause r 2048 (sparseMask 0x5ad05b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq730 r) rfl
  let h1 := neg h (eq728 r) rfl
  h0.2.1 h1

theorem seed2049 (r : Model) : Yes (asgn r) (seeds 2049) :=
  moveClause r 2049 (sparseMask 0x5ab05b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq730 r) rfl
  let h1 := neg h (eq727 r) rfl
  h0.2.2.1 h1

theorem seed2050 (r : Model) : Yes (asgn r) (seeds 2050) :=
  moveClause r 2050 (sparseMask 0x5a905b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq730 r) rfl
  let h1 := neg h (eq726 r) rfl
  h0.2.2.2 h1

theorem seed2051 (r : Model) : Yes (asgn r) (seeds 2051) :=
  moveClause r 2051 (sparseMask 0x5aa05ac05ae05b005b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq730 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq728 r) rfl
  let h3 := pos h (eq727 r) rfl
  let h4 := pos h (eq726 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2052 (r : Model) : Yes (asgn r) (seeds 2052) :=
  moveClause r 2052 (sparseMask 0x50d05b2) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := pos h (eq730 r) rfl
  h1 ⟨(fun x : q729 r => r.q.back 4 6 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q728 r => r.q.back 4 6 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q727 r => r.q.back 4 6 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q726 r => r.q.back 4 6 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩)⟩

theorem seed2053 (r : Model) : Yes (asgn r) (seeds 2053) :=
  moveClause r 2053 (sparseMask 0xee0513) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 ((r.q.sub 4 7 h0))

theorem seed2054 (r : Model) : Yes (asgn r) (seeds 2054) :=
  moveClause r 2054 (sparseMask 0x51305b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq731 r) rfl
  r.q.asymm 4 7 h0 h1

theorem seed2055 (r : Model) : Yes (asgn r) (seeds 2055) :=
  moveClause r 2055 (sparseMask 0x10005b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq732 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2056 (r : Model) : Yes (asgn r) (seeds 2056) :=
  moveClause r 2056 (sparseMask 0x12005b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq732 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed2057 (r : Model) : Yes (asgn r) (seeds 2057) :=
  moveClause r 2057 (sparseMask 0xff011f05b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq732 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2058 (r : Model) : Yes (asgn r) (seeds 2058) :=
  moveClause r 2058 (sparseMask 0x10405b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq733 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed2059 (r : Model) : Yes (asgn r) (seeds 2059) :=
  moveClause r 2059 (sparseMask 0x14c05b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq733 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2060 (r : Model) : Yes (asgn r) (seeds 2060) :=
  moveClause r 2060 (sparseMask 0x103014b05b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq733 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2061 (r : Model) : Yes (asgn r) (seeds 2061) :=
  moveClause r 2061 (sparseMask 0x10c05b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq734 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2062 (r : Model) : Yes (asgn r) (seeds 2062) :=
  moveClause r 2062 (sparseMask 0x17605b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq734 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2063 (r : Model) : Yes (asgn r) (seeds 2063) :=
  moveClause r 2063 (sparseMask 0x10b017505ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq734 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2064 (r : Model) : Yes (asgn r) (seeds 2064) :=
  moveClause r 2064 (sparseMask 0x11005bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq735 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2065 (r : Model) : Yes (asgn r) (seeds 2065) :=
  moveClause r 2065 (sparseMask 0x17a05bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq735 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2066 (r : Model) : Yes (asgn r) (seeds 2066) :=
  moveClause r 2066 (sparseMask 0x10f017905bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq735 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2067 (r : Model) : Yes (asgn r) (seeds 2067) :=
  moveClause r 2067 (sparseMask 0x11405bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq736 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2068 (r : Model) : Yes (asgn r) (seeds 2068) :=
  moveClause r 2068 (sparseMask 0x17e05bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq736 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2069 (r : Model) : Yes (asgn r) (seeds 2069) :=
  moveClause r 2069 (sparseMask 0x113017d05be) (by decide +kernel) fun h =>
  let h0 := pos h (eq736 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2070 (r : Model) : Yes (asgn r) (seeds 2070) :=
  moveClause r 2070 (sparseMask 0x5bd05bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq737 r) rfl
  let h1 := neg h (eq736 r) rfl
  h0.1 h1

theorem seed2071 (r : Model) : Yes (asgn r) (seeds 2071) :=
  moveClause r 2071 (sparseMask 0x5bb05bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq737 r) rfl
  let h1 := neg h (eq735 r) rfl
  h0.2.1 h1

theorem seed2072 (r : Model) : Yes (asgn r) (seeds 2072) :=
  moveClause r 2072 (sparseMask 0x5b905bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq737 r) rfl
  let h1 := neg h (eq734 r) rfl
  h0.2.2.1 h1

theorem seed2073 (r : Model) : Yes (asgn r) (seeds 2073) :=
  moveClause r 2073 (sparseMask 0x5b705bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq737 r) rfl
  let h1 := neg h (eq733 r) rfl
  h0.2.2.2.1 h1

theorem seed2074 (r : Model) : Yes (asgn r) (seeds 2074) :=
  moveClause r 2074 (sparseMask 0x5b505bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq737 r) rfl
  let h1 := neg h (eq732 r) rfl
  h0.2.2.2.2 h1

theorem seed2075 (r : Model) : Yes (asgn r) (seeds 2075) :=
  moveClause r 2075 (sparseMask 0x5b605b805ba05bc05be05c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq737 r) rfl
  let h1 := pos h (eq736 r) rfl
  let h2 := pos h (eq735 r) rfl
  let h3 := pos h (eq734 r) rfl
  let h4 := pos h (eq733 r) rfl
  let h5 := pos h (eq732 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2076 (r : Model) : Yes (asgn r) (seeds 2076) :=
  moveClause r 2076 (sparseMask 0x51305c0) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := pos h (eq737 r) rfl
  h1 ⟨(fun x : q736 r => r.q.forward 4 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q735 r => r.q.forward 4 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q734 r => r.q.forward 4 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q733 r => r.q.forward 4 7 6 h0 x.1 x.2),(fun x : q732 r => r.q.forward 4 7 5 h0 x.1 x.2)⟩

theorem seed2077 (r : Model) : Yes (asgn r) (seeds 2077) :=
  moveClause r 2077 (sparseMask 0x18405c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq738 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed2078 (r : Model) : Yes (asgn r) (seeds 2078) :=
  moveClause r 2078 (sparseMask 0x51c05c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq738 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed2079 (r : Model) : Yes (asgn r) (seeds 2079) :=
  moveClause r 2079 (sparseMask 0x183051b05c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq738 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2080 (r : Model) : Yes (asgn r) (seeds 2080) :=
  moveClause r 2080 (sparseMask 0x18805c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq739 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed2081 (r : Model) : Yes (asgn r) (seeds 2081) :=
  moveClause r 2081 (sparseMask 0x52205c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq739 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed2082 (r : Model) : Yes (asgn r) (seeds 2082) :=
  moveClause r 2082 (sparseMask 0x187052105c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq739 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2083 (r : Model) : Yes (asgn r) (seeds 2083) :=
  moveClause r 2083 (sparseMask 0x18c05c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq740 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed2084 (r : Model) : Yes (asgn r) (seeds 2084) :=
  moveClause r 2084 (sparseMask 0x52805c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq740 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed2085 (r : Model) : Yes (asgn r) (seeds 2085) :=
  moveClause r 2085 (sparseMask 0x18b052705c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq740 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2086 (r : Model) : Yes (asgn r) (seeds 2086) :=
  moveClause r 2086 (sparseMask 0x5c505c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq741 r) rfl
  let h1 := neg h (eq740 r) rfl
  h0.1 h1

theorem seed2087 (r : Model) : Yes (asgn r) (seeds 2087) :=
  moveClause r 2087 (sparseMask 0x5c305c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq741 r) rfl
  let h1 := neg h (eq739 r) rfl
  h0.2.1 h1

theorem seed2088 (r : Model) : Yes (asgn r) (seeds 2088) :=
  moveClause r 2088 (sparseMask 0x5c105c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq741 r) rfl
  let h1 := neg h (eq738 r) rfl
  h0.2.2 h1

theorem seed2089 (r : Model) : Yes (asgn r) (seeds 2089) :=
  moveClause r 2089 (sparseMask 0x5c205c405c605c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq741 r) rfl
  let h1 := pos h (eq740 r) rfl
  let h2 := pos h (eq739 r) rfl
  let h3 := pos h (eq738 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2090 (r : Model) : Yes (asgn r) (seeds 2090) :=
  moveClause r 2090 (sparseMask 0x51305c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := pos h (eq741 r) rfl
  h1 ⟨(fun x : q740 r => r.q.back 4 7 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q739 r => r.q.back 4 7 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q738 r => r.q.back 4 7 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩)⟩

theorem seed2091 (r : Model) : Yes (asgn r) (seeds 2091) :=
  moveClause r 2091 (sparseMask 0xf20519) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 ((r.q.sub 4 8 h0))

theorem seed2092 (r : Model) : Yes (asgn r) (seeds 2092) :=
  moveClause r 2092 (sparseMask 0x51905c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq742 r) rfl
  r.q.asymm 4 8 h0 h1

theorem seed2093 (r : Model) : Yes (asgn r) (seeds 2093) :=
  moveClause r 2093 (sparseMask 0x10005cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq743 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2094 (r : Model) : Yes (asgn r) (seeds 2094) :=
  moveClause r 2094 (sparseMask 0x12405cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq743 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed2095 (r : Model) : Yes (asgn r) (seeds 2095) :=
  moveClause r 2095 (sparseMask 0xff012305cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq743 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2096 (r : Model) : Yes (asgn r) (seeds 2096) :=
  moveClause r 2096 (sparseMask 0x10405cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq744 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed2097 (r : Model) : Yes (asgn r) (seeds 2097) :=
  moveClause r 2097 (sparseMask 0x15005cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq744 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed2098 (r : Model) : Yes (asgn r) (seeds 2098) :=
  moveClause r 2098 (sparseMask 0x103014f05ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq744 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2099 (r : Model) : Yes (asgn r) (seeds 2099) :=
  moveClause r 2099 (sparseMask 0x10805cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq745 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2100 (r : Model) : Yes (asgn r) (seeds 2100) :=
  moveClause r 2100 (sparseMask 0x17605cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq745 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2101 (r : Model) : Yes (asgn r) (seeds 2101) :=
  moveClause r 2101 (sparseMask 0x107017505d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq745 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2102 (r : Model) : Yes (asgn r) (seeds 2102) :=
  moveClause r 2102 (sparseMask 0x11005d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq746 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2103 (r : Model) : Yes (asgn r) (seeds 2103) :=
  moveClause r 2103 (sparseMask 0x19a05d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq746 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2104 (r : Model) : Yes (asgn r) (seeds 2104) :=
  moveClause r 2104 (sparseMask 0x10f019905d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq746 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2105 (r : Model) : Yes (asgn r) (seeds 2105) :=
  moveClause r 2105 (sparseMask 0x11405d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq747 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2106 (r : Model) : Yes (asgn r) (seeds 2106) :=
  moveClause r 2106 (sparseMask 0x19e05d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq747 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2107 (r : Model) : Yes (asgn r) (seeds 2107) :=
  moveClause r 2107 (sparseMask 0x113019d05d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq747 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2108 (r : Model) : Yes (asgn r) (seeds 2108) :=
  moveClause r 2108 (sparseMask 0x5d305d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq748 r) rfl
  let h1 := neg h (eq747 r) rfl
  h0.1 h1

theorem seed2109 (r : Model) : Yes (asgn r) (seeds 2109) :=
  moveClause r 2109 (sparseMask 0x5d105d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq748 r) rfl
  let h1 := neg h (eq746 r) rfl
  h0.2.1 h1

theorem seed2110 (r : Model) : Yes (asgn r) (seeds 2110) :=
  moveClause r 2110 (sparseMask 0x5cf05d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq748 r) rfl
  let h1 := neg h (eq745 r) rfl
  h0.2.2.1 h1

theorem seed2111 (r : Model) : Yes (asgn r) (seeds 2111) :=
  moveClause r 2111 (sparseMask 0x5cd05d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq748 r) rfl
  let h1 := neg h (eq744 r) rfl
  h0.2.2.2.1 h1

theorem seed2112 (r : Model) : Yes (asgn r) (seeds 2112) :=
  moveClause r 2112 (sparseMask 0x5cb05d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq748 r) rfl
  let h1 := neg h (eq743 r) rfl
  h0.2.2.2.2 h1

theorem seed2113 (r : Model) : Yes (asgn r) (seeds 2113) :=
  moveClause r 2113 (sparseMask 0x5cc05ce05d005d205d405d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq748 r) rfl
  let h1 := pos h (eq747 r) rfl
  let h2 := pos h (eq746 r) rfl
  let h3 := pos h (eq745 r) rfl
  let h4 := pos h (eq744 r) rfl
  let h5 := pos h (eq743 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2114 (r : Model) : Yes (asgn r) (seeds 2114) :=
  moveClause r 2114 (sparseMask 0x51905d6) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := pos h (eq748 r) rfl
  h1 ⟨(fun x : q747 r => r.q.forward 4 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q746 r => r.q.forward 4 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q745 r => r.q.forward 4 8 7 h0 x.1 x.2),(fun x : q744 r => r.q.forward 4 8 6 h0 x.1 x.2),(fun x : q743 r => r.q.forward 4 8 5 h0 x.1 x.2)⟩

theorem seed2115 (r : Model) : Yes (asgn r) (seeds 2115) :=
  moveClause r 2115 (sparseMask 0x1a405d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq749 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed2116 (r : Model) : Yes (asgn r) (seeds 2116) :=
  moveClause r 2116 (sparseMask 0x52205d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq749 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed2117 (r : Model) : Yes (asgn r) (seeds 2117) :=
  moveClause r 2117 (sparseMask 0x1a3052105d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq749 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2118 (r : Model) : Yes (asgn r) (seeds 2118) :=
  moveClause r 2118 (sparseMask 0x1a805d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq750 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed2119 (r : Model) : Yes (asgn r) (seeds 2119) :=
  moveClause r 2119 (sparseMask 0x52805d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq750 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed2120 (r : Model) : Yes (asgn r) (seeds 2120) :=
  moveClause r 2120 (sparseMask 0x1a7052705da) (by decide +kernel) fun h =>
  let h0 := pos h (eq750 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2121 (r : Model) : Yes (asgn r) (seeds 2121) :=
  moveClause r 2121 (sparseMask 0x5d905db) (by decide +kernel) fun h =>
  let h0 := neg h (eq751 r) rfl
  let h1 := neg h (eq750 r) rfl
  h0.1 h1

theorem seed2122 (r : Model) : Yes (asgn r) (seeds 2122) :=
  moveClause r 2122 (sparseMask 0x5d705db) (by decide +kernel) fun h =>
  let h0 := neg h (eq751 r) rfl
  let h1 := neg h (eq749 r) rfl
  h0.2 h1

theorem seed2123 (r : Model) : Yes (asgn r) (seeds 2123) :=
  moveClause r 2123 (sparseMask 0x5d805da05dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq751 r) rfl
  let h1 := pos h (eq750 r) rfl
  let h2 := pos h (eq749 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2124 (r : Model) : Yes (asgn r) (seeds 2124) :=
  moveClause r 2124 (sparseMask 0x51905dc) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := pos h (eq751 r) rfl
  h1 ⟨(fun x : q750 r => r.q.back 4 8 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q749 r => r.q.back 4 8 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩)⟩

theorem seed2125 (r : Model) : Yes (asgn r) (seeds 2125) :=
  moveClause r 2125 (sparseMask 0xf6051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 ((r.q.sub 4 9 h0))

theorem seed2126 (r : Model) : Yes (asgn r) (seeds 2126) :=
  moveClause r 2126 (sparseMask 0x51f05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq752 r) rfl
  r.q.asymm 4 9 h0 h1

theorem seed2127 (r : Model) : Yes (asgn r) (seeds 2127) :=
  moveClause r 2127 (sparseMask 0x10005df) (by decide +kernel) fun h =>
  let h0 := neg h (eq753 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2128 (r : Model) : Yes (asgn r) (seeds 2128) :=
  moveClause r 2128 (sparseMask 0x12805df) (by decide +kernel) fun h =>
  let h0 := neg h (eq753 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed2129 (r : Model) : Yes (asgn r) (seeds 2129) :=
  moveClause r 2129 (sparseMask 0xff012705e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq753 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2130 (r : Model) : Yes (asgn r) (seeds 2130) :=
  moveClause r 2130 (sparseMask 0x10405e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq754 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed2131 (r : Model) : Yes (asgn r) (seeds 2131) :=
  moveClause r 2131 (sparseMask 0x15405e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq754 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed2132 (r : Model) : Yes (asgn r) (seeds 2132) :=
  moveClause r 2132 (sparseMask 0x103015305e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq754 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2133 (r : Model) : Yes (asgn r) (seeds 2133) :=
  moveClause r 2133 (sparseMask 0x10805e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq755 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2134 (r : Model) : Yes (asgn r) (seeds 2134) :=
  moveClause r 2134 (sparseMask 0x17a05e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq755 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2135 (r : Model) : Yes (asgn r) (seeds 2135) :=
  moveClause r 2135 (sparseMask 0x107017905e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq755 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2136 (r : Model) : Yes (asgn r) (seeds 2136) :=
  moveClause r 2136 (sparseMask 0x10c05e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq756 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2137 (r : Model) : Yes (asgn r) (seeds 2137) :=
  moveClause r 2137 (sparseMask 0x19a05e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq756 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2138 (r : Model) : Yes (asgn r) (seeds 2138) :=
  moveClause r 2138 (sparseMask 0x10b019905e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq756 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2139 (r : Model) : Yes (asgn r) (seeds 2139) :=
  moveClause r 2139 (sparseMask 0x11405e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq757 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2140 (r : Model) : Yes (asgn r) (seeds 2140) :=
  moveClause r 2140 (sparseMask 0x1b805e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq757 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2141 (r : Model) : Yes (asgn r) (seeds 2141) :=
  moveClause r 2141 (sparseMask 0x11301b705e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq757 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2142 (r : Model) : Yes (asgn r) (seeds 2142) :=
  moveClause r 2142 (sparseMask 0x5e705e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq758 r) rfl
  let h1 := neg h (eq757 r) rfl
  h0.1 h1

theorem seed2143 (r : Model) : Yes (asgn r) (seeds 2143) :=
  moveClause r 2143 (sparseMask 0x5e505e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq758 r) rfl
  let h1 := neg h (eq756 r) rfl
  h0.2.1 h1

theorem seed2144 (r : Model) : Yes (asgn r) (seeds 2144) :=
  moveClause r 2144 (sparseMask 0x5e305e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq758 r) rfl
  let h1 := neg h (eq755 r) rfl
  h0.2.2.1 h1

theorem seed2145 (r : Model) : Yes (asgn r) (seeds 2145) :=
  moveClause r 2145 (sparseMask 0x5e105e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq758 r) rfl
  let h1 := neg h (eq754 r) rfl
  h0.2.2.2.1 h1

theorem seed2146 (r : Model) : Yes (asgn r) (seeds 2146) :=
  moveClause r 2146 (sparseMask 0x5df05e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq758 r) rfl
  let h1 := neg h (eq753 r) rfl
  h0.2.2.2.2 h1

theorem seed2147 (r : Model) : Yes (asgn r) (seeds 2147) :=
  moveClause r 2147 (sparseMask 0x5e005e205e405e605e805ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq758 r) rfl
  let h1 := pos h (eq757 r) rfl
  let h2 := pos h (eq756 r) rfl
  let h3 := pos h (eq755 r) rfl
  let h4 := pos h (eq754 r) rfl
  let h5 := pos h (eq753 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2148 (r : Model) : Yes (asgn r) (seeds 2148) :=
  moveClause r 2148 (sparseMask 0x51f05ea) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := pos h (eq758 r) rfl
  h1 ⟨(fun x : q757 r => r.q.forward 4 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q756 r => r.q.forward 4 9 8 h0 x.1 x.2),(fun x : q755 r => r.q.forward 4 9 7 h0 x.1 x.2),(fun x : q754 r => r.q.forward 4 9 6 h0 x.1 x.2),(fun x : q753 r => r.q.forward 4 9 5 h0 x.1 x.2)⟩

theorem seed2149 (r : Model) : Yes (asgn r) (seeds 2149) :=
  moveClause r 2149 (sparseMask 0x1be05eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq759 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed2150 (r : Model) : Yes (asgn r) (seeds 2150) :=
  moveClause r 2150 (sparseMask 0x52805eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq759 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed2151 (r : Model) : Yes (asgn r) (seeds 2151) :=
  moveClause r 2151 (sparseMask 0x1bd052705ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq759 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2152 (r : Model) : Yes (asgn r) (seeds 2152) :=
  moveClause r 2152 (sparseMask 0x51f05eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq759 r) rfl
  (fun x : q759 r => r.q.back 4 9 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩) h1

theorem seed2153 (r : Model) : Yes (asgn r) (seeds 2153) :=
  moveClause r 2153 (sparseMask 0xfa0525) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 ((r.q.sub 4 10 h0))

theorem seed2154 (r : Model) : Yes (asgn r) (seeds 2154) :=
  moveClause r 2154 (sparseMask 0x52505ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq760 r) rfl
  r.q.asymm 4 10 h0 h1

theorem seed2155 (r : Model) : Yes (asgn r) (seeds 2155) :=
  moveClause r 2155 (sparseMask 0x10005ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq761 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2156 (r : Model) : Yes (asgn r) (seeds 2156) :=
  moveClause r 2156 (sparseMask 0x12c05ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq761 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed2157 (r : Model) : Yes (asgn r) (seeds 2157) :=
  moveClause r 2157 (sparseMask 0xff012b05f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq761 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2158 (r : Model) : Yes (asgn r) (seeds 2158) :=
  moveClause r 2158 (sparseMask 0x10405f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq762 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed2159 (r : Model) : Yes (asgn r) (seeds 2159) :=
  moveClause r 2159 (sparseMask 0x15805f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq762 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

end ElevenFiveSAT
