import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11880 (r : Model) : Yes (asgn r) (seeds 11880) :=
  moveClause r 11880 (sparseMask 0xda1d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3892 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11881 (r : Model) : Yes (asgn r) (seeds 11881) :=
  moveClause r 11881 (sparseMask 0x19e1d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3892 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11883 (r : Model) : Yes (asgn r) (seeds 11883) :=
  moveClause r 11883 (sparseMask 0xe6010b0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 ((r.q.mono 8 4 5 h0 (swap r 5 8 h1)))

theorem seed11884 (r : Model) : Yes (asgn r) (seeds 11884) :=
  moveClause r 11884 (sparseMask 0x10b058106b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.route 8 4 5 h0 h1 h2

theorem seed11886 (r : Model) : Yes (asgn r) (seeds 11886) :=
  moveClause r 11886 (sparseMask 0x1321d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3893 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11887 (r : Model) : Yes (asgn r) (seeds 11887) :=
  moveClause r 11887 (sparseMask 0x1501d13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3893 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11888 (r : Model) : Yes (asgn r) (seeds 11888) :=
  moveClause r 11888 (sparseMask 0x1361d15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3894 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed11889 (r : Model) : Yes (asgn r) (seeds 11889) :=
  moveClause r 11889 (sparseMask 0x19a1d17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3895 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11890 (r : Model) : Yes (asgn r) (seeds 11890) :=
  moveClause r 11890 (sparseMask 0x19e1d19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3896 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11892 (r : Model) : Yes (asgn r) (seeds 11892) :=
  moveClause r 11892 (sparseMask 0xea010b014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 ((r.q.mono 8 4 6 h0 (swap r 6 8 h1)))

theorem seed11893 (r : Model) : Yes (asgn r) (seeds 11893) :=
  moveClause r 11893 (sparseMask 0x10b059b0783) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.route 8 4 6 h0 h1 h2

theorem seed11895 (r : Model) : Yes (asgn r) (seeds 11895) :=
  moveClause r 11895 (sparseMask 0xed1d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3897 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed11896 (r : Model) : Yes (asgn r) (seeds 11896) :=
  moveClause r 11896 (sparseMask 0x15e1d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3897 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed11897 (r : Model) : Yes (asgn r) (seeds 11897) :=
  moveClause r 11897 (sparseMask 0x1761d1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3897 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11898 (r : Model) : Yes (asgn r) (seeds 11898) :=
  moveClause r 11898 (sparseMask 0xf51d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3898 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11899 (r : Model) : Yes (asgn r) (seeds 11899) :=
  moveClause r 11899 (sparseMask 0x1661d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3898 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11900 (r : Model) : Yes (asgn r) (seeds 11900) :=
  moveClause r 11900 (sparseMask 0x19a1d1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3898 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11901 (r : Model) : Yes (asgn r) (seeds 11901) :=
  moveClause r 11901 (sparseMask 0xf91d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3899 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11902 (r : Model) : Yes (asgn r) (seeds 11902) :=
  moveClause r 11902 (sparseMask 0x16a1d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3899 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11903 (r : Model) : Yes (asgn r) (seeds 11903) :=
  moveClause r 11903 (sparseMask 0x19e1d1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3899 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11905 (r : Model) : Yes (asgn r) (seeds 11905) :=
  moveClause r 11905 (sparseMask 0xee010b0175) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 ((r.q.mono 8 4 7 h0 (swap r 7 8 h1)))

theorem seed11906 (r : Model) : Yes (asgn r) (seeds 11906) :=
  moveClause r 11906 (sparseMask 0x10b05b3083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.route 8 4 7 h0 h1 h2

theorem seed11908 (r : Model) : Yes (asgn r) (seeds 11908) :=
  moveClause r 11908 (sparseMask 0xf51d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3900 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11909 (r : Model) : Yes (asgn r) (seeds 11909) :=
  moveClause r 11909 (sparseMask 0x1881d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3900 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed11910 (r : Model) : Yes (asgn r) (seeds 11910) :=
  moveClause r 11910 (sparseMask 0x19a1d21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3900 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11911 (r : Model) : Yes (asgn r) (seeds 11911) :=
  moveClause r 11911 (sparseMask 0xf91d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3901 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11912 (r : Model) : Yes (asgn r) (seeds 11912) :=
  moveClause r 11912 (sparseMask 0x18c1d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3901 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed11913 (r : Model) : Yes (asgn r) (seeds 11913) :=
  moveClause r 11913 (sparseMask 0x19e1d23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3901 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11914 (r : Model) : Yes (asgn r) (seeds 11914) :=
  moveClause r 11914 (sparseMask 0xfa018b019d1d24) (by decide +kernel) fun h =>
  let h0 := pos h (eq3901 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq208 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed11916 (r : Model) : Yes (asgn r) (seeds 11916) :=
  moveClause r 11916 (sparseMask 0xf6010b0199) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 ((r.q.mono 8 4 9 h0 h1))

theorem seed11917 (r : Model) : Yes (asgn r) (seeds 11917) :=
  moveClause r 11917 (sparseMask 0x10b05dd0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.route 8 4 9 h0 h1 h2

theorem seed11919 (r : Model) : Yes (asgn r) (seeds 11919) :=
  moveClause r 11919 (sparseMask 0xf91d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3902 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11920 (r : Model) : Yes (asgn r) (seeds 11920) :=
  moveClause r 11920 (sparseMask 0x19e1d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3902 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed11921 (r : Model) : Yes (asgn r) (seeds 11921) :=
  moveClause r 11921 (sparseMask 0x1be1d25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3902 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11923 (r : Model) : Yes (asgn r) (seeds 11923) :=
  moveClause r 11923 (sparseMask 0xfa010b019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq126 r) rfl
  h2 ((r.q.mono 8 4 10 h0 h1))

theorem seed11924 (r : Model) : Yes (asgn r) (seeds 11924) :=
  moveClause r 11924 (sparseMask 0x10b05ed0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.route 8 4 10 h0 h1 h2

theorem seed11925 (r : Model) : Yes (asgn r) (seeds 11925) :=
  moveClause r 11925 (sparseMask 0x52505c908f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq1149 r) rfl
  r.q.triangle 8 4 10 h0 h1 h2

theorem seed11928 (r : Model) : Yes (asgn r) (seeds 11928) :=
  moveClause r 11928 (sparseMask 0x30004d0139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 (swap r 5 0 (r.q.mono 8 5 0 h0 (swap r 0 8 h1)))

theorem seed11929 (r : Model) : Yes (asgn r) (seeds 11929) :=
  moveClause r 11929 (sparseMask 0x3101390191) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.route 8 5 0 h0 h1 h2

theorem seed11931 (r : Model) : Yes (asgn r) (seeds 11931) :=
  moveClause r 11931 (sparseMask 0xe1d27) (by decide +kernel) fun h =>
  let h0 := neg h (eq3903 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11932 (r : Model) : Yes (asgn r) (seeds 11932) :=
  moveClause r 11932 (sparseMask 0x141d29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3904 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed11933 (r : Model) : Yes (asgn r) (seeds 11933) :=
  moveClause r 11933 (sparseMask 0x1271d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3905 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed11934 (r : Model) : Yes (asgn r) (seeds 11934) :=
  moveClause r 11934 (sparseMask 0x201d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3905 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11935 (r : Model) : Yes (asgn r) (seeds 11935) :=
  moveClause r 11935 (sparseMask 0x19a1d2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3905 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11936 (r : Model) : Yes (asgn r) (seeds 11936) :=
  moveClause r 11936 (sparseMask 0x12b1d2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3906 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed11937 (r : Model) : Yes (asgn r) (seeds 11937) :=
  moveClause r 11937 (sparseMask 0x19e1d2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3906 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11939 (r : Model) : Yes (asgn r) (seeds 11939) :=
  moveClause r 11939 (sparseMask 0x2d004c0139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := pos h (eq39 r) rfl
  h2 (r.q.trans 8 5 1 h0 h1)

theorem seed11940 (r : Model) : Yes (asgn r) (seeds 11940) :=
  moveClause r 11940 (sparseMask 0xa001b0139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 (swap r 5 1 (r.q.mono 8 5 1 h0 (swap r 1 8 h1)))

theorem seed11942 (r : Model) : Yes (asgn r) (seeds 11942) :=
  moveClause r 11942 (sparseMask 0x381d2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3907 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11943 (r : Model) : Yes (asgn r) (seeds 11943) :=
  moveClause r 11943 (sparseMask 0x421d31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3908 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed11944 (r : Model) : Yes (asgn r) (seeds 11944) :=
  moveClause r 11944 (sparseMask 0x19a1d33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3909 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11945 (r : Model) : Yes (asgn r) (seeds 11945) :=
  moveClause r 11945 (sparseMask 0x19e1d35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3910 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11947 (r : Model) : Yes (asgn r) (seeds 11947) :=
  moveClause r 11947 (sparseMask 0x8b00980139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := pos h (eq77 r) rfl
  h2 (r.q.trans 8 5 2 h0 h1)

theorem seed11948 (r : Model) : Yes (asgn r) (seeds 11948) :=
  moveClause r 11948 (sparseMask 0x72007d0139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 (swap r 5 2 (r.q.mono 8 5 2 h0 (swap r 2 8 h1)))

theorem seed11949 (r : Model) : Yes (asgn r) (seeds 11949) :=
  moveClause r 11949 (sparseMask 0x13902f103bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.route 8 5 2 h0 h1 h2

theorem seed11951 (r : Model) : Yes (asgn r) (seeds 11951) :=
  moveClause r 11951 (sparseMask 0x11b1d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3911 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed11952 (r : Model) : Yes (asgn r) (seeds 11952) :=
  moveClause r 11952 (sparseMask 0x901d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3911 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11953 (r : Model) : Yes (asgn r) (seeds 11953) :=
  moveClause r 11953 (sparseMask 0x1501d37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3911 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11954 (r : Model) : Yes (asgn r) (seeds 11954) :=
  moveClause r 11954 (sparseMask 0x941d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3912 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed11955 (r : Model) : Yes (asgn r) (seeds 11955) :=
  moveClause r 11955 (sparseMask 0x1761d39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3912 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11956 (r : Model) : Yes (asgn r) (seeds 11956) :=
  moveClause r 11956 (sparseMask 0x9c1d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3913 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11957 (r : Model) : Yes (asgn r) (seeds 11957) :=
  moveClause r 11957 (sparseMask 0x19a1d3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3913 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11958 (r : Model) : Yes (asgn r) (seeds 11958) :=
  moveClause r 11958 (sparseMask 0xa01d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3914 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11959 (r : Model) : Yes (asgn r) (seeds 11959) :=
  moveClause r 11959 (sparseMask 0x19e1d3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3914 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11961 (r : Model) : Yes (asgn r) (seeds 11961) :=
  moveClause r 11961 (sparseMask 0xc500d20139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := pos h (eq106 r) rfl
  h2 (r.q.trans 8 5 3 h0 h1)

theorem seed11962 (r : Model) : Yes (asgn r) (seeds 11962) :=
  moveClause r 11962 (sparseMask 0xac00b70139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 (swap r 5 3 (r.q.mono 8 5 3 h0 (swap r 3 8 h1)))

theorem seed11963 (r : Model) : Yes (asgn r) (seeds 11963) :=
  moveClause r 11963 (sparseMask 0x13903ff04c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.route 8 5 3 h0 h1 h2

theorem seed11965 (r : Model) : Yes (asgn r) (seeds 11965) :=
  moveClause r 11965 (sparseMask 0x1501d3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3915 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11966 (r : Model) : Yes (asgn r) (seeds 11966) :=
  moveClause r 11966 (sparseMask 0xce1d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3916 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed11967 (r : Model) : Yes (asgn r) (seeds 11967) :=
  moveClause r 11967 (sparseMask 0x1761d41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3916 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11968 (r : Model) : Yes (asgn r) (seeds 11968) :=
  moveClause r 11968 (sparseMask 0xd61d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3917 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11969 (r : Model) : Yes (asgn r) (seeds 11969) :=
  moveClause r 11969 (sparseMask 0x19a1d43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3917 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11970 (r : Model) : Yes (asgn r) (seeds 11970) :=
  moveClause r 11970 (sparseMask 0xda1d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3918 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11971 (r : Model) : Yes (asgn r) (seeds 11971) :=
  moveClause r 11971 (sparseMask 0x19e1d45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3918 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11973 (r : Model) : Yes (asgn r) (seeds 11973) :=
  moveClause r 11973 (sparseMask 0xff010c0139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := pos h (eq135 r) rfl
  h2 (r.q.trans 8 5 4 h0 h1)

theorem seed11974 (r : Model) : Yes (asgn r) (seeds 11974) :=
  moveClause r 11974 (sparseMask 0xe600f10139) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 (swap r 5 4 (r.q.mono 8 5 4 h0 (swap r 4 8 h1)))

theorem seed11975 (r : Model) : Yes (asgn r) (seeds 11975) :=
  moveClause r 11975 (sparseMask 0x139050705c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.route 8 5 4 h0 h1 h2

theorem seed11977 (r : Model) : Yes (asgn r) (seeds 11977) :=
  moveClause r 11977 (sparseMask 0x1501d47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3919 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11978 (r : Model) : Yes (asgn r) (seeds 11978) :=
  moveClause r 11978 (sparseMask 0x1761d49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3920 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11979 (r : Model) : Yes (asgn r) (seeds 11979) :=
  moveClause r 11979 (sparseMask 0x19a1d4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3921 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11980 (r : Model) : Yes (asgn r) (seeds 11980) :=
  moveClause r 11980 (sparseMask 0x19e1d4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3922 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11982 (r : Model) : Yes (asgn r) (seeds 11982) :=
  moveClause r 11982 (sparseMask 0x11c0139014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 ((r.q.mono 8 5 6 h0 (swap r 6 8 h1)))

theorem seed11983 (r : Model) : Yes (asgn r) (seeds 11983) :=
  moveClause r 11983 (sparseMask 0x13906870783) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.route 8 5 6 h0 h1 h2

theorem seed11985 (r : Model) : Yes (asgn r) (seeds 11985) :=
  moveClause r 11985 (sparseMask 0x1761d4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3923 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11986 (r : Model) : Yes (asgn r) (seeds 11986) :=
  moveClause r 11986 (sparseMask 0x1661d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3924 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11987 (r : Model) : Yes (asgn r) (seeds 11987) :=
  moveClause r 11987 (sparseMask 0x19a1d51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3924 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11988 (r : Model) : Yes (asgn r) (seeds 11988) :=
  moveClause r 11988 (sparseMask 0x16a1d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3925 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11989 (r : Model) : Yes (asgn r) (seeds 11989) :=
  moveClause r 11989 (sparseMask 0x19e1d53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3925 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11991 (r : Model) : Yes (asgn r) (seeds 11991) :=
  moveClause r 11991 (sparseMask 0x12001390175) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 ((r.q.mono 8 5 7 h0 (swap r 7 8 h1)))

theorem seed11992 (r : Model) : Yes (asgn r) (seeds 11992) :=
  moveClause r 11992 (sparseMask 0x139069d083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.route 8 5 7 h0 h1 h2

theorem seed11994 (r : Model) : Yes (asgn r) (seeds 11994) :=
  moveClause r 11994 (sparseMask 0x19a1d55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3926 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11995 (r : Model) : Yes (asgn r) (seeds 11995) :=
  moveClause r 11995 (sparseMask 0x12b1d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3927 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed11996 (r : Model) : Yes (asgn r) (seeds 11996) :=
  moveClause r 11996 (sparseMask 0x19e1d57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3927 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11998 (r : Model) : Yes (asgn r) (seeds 11998) :=
  moveClause r 11998 (sparseMask 0x12801390199) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq149 r) rfl
  h2 ((r.q.mono 8 5 9 h0 h1))

theorem seed11999 (r : Model) : Yes (asgn r) (seeds 11999) :=
  moveClause r 11999 (sparseMask 0x13906c30871) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.route 8 5 9 h0 h1 h2

theorem seed12001 (r : Model) : Yes (asgn r) (seeds 12001) :=
  moveClause r 12001 (sparseMask 0x12b1d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3928 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed12002 (r : Model) : Yes (asgn r) (seeds 12002) :=
  moveClause r 12002 (sparseMask 0x19e1d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3928 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed12003 (r : Model) : Yes (asgn r) (seeds 12003) :=
  moveClause r 12003 (sparseMask 0x1be1d59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3928 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed12005 (r : Model) : Yes (asgn r) (seeds 12005) :=
  moveClause r 12005 (sparseMask 0x12c0139019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq151 r) rfl
  h2 ((r.q.mono 8 5 10 h0 h1))

theorem seed12006 (r : Model) : Yes (asgn r) (seeds 12006) :=
  moveClause r 12006 (sparseMask 0x13906d10877) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.route 8 5 10 h0 h1 h2

theorem seed12009 (r : Model) : Yes (asgn r) (seeds 12009) :=
  moveClause r 12009 (sparseMask 0x3a004d0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 (swap r 6 0 (r.q.mono 8 6 0 h0 (swap r 0 8 h1)))

theorem seed12010 (r : Model) : Yes (asgn r) (seeds 12010) :=
  moveClause r 12010 (sparseMask 0x3b01610191) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq31 r) rfl
  r.q.route 8 6 0 h0 h1 h2

theorem seed12012 (r : Model) : Yes (asgn r) (seeds 12012) :=
  moveClause r 12012 (sparseMask 0x81d5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3929 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed12013 (r : Model) : Yes (asgn r) (seeds 12013) :=
  moveClause r 12013 (sparseMask 0x141d5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3930 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed12014 (r : Model) : Yes (asgn r) (seeds 12014) :=
  moveClause r 12014 (sparseMask 0x201d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3931 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed12015 (r : Model) : Yes (asgn r) (seeds 12015) :=
  moveClause r 12015 (sparseMask 0x19a1d5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3931 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12016 (r : Model) : Yes (asgn r) (seeds 12016) :=
  moveClause r 12016 (sparseMask 0x1571d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3932 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed12017 (r : Model) : Yes (asgn r) (seeds 12017) :=
  moveClause r 12017 (sparseMask 0x19e1d61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3932 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12019 (r : Model) : Yes (asgn r) (seeds 12019) :=
  moveClause r 12019 (sparseMask 0x37004c0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := pos h (eq39 r) rfl
  h2 (r.q.trans 8 6 1 h0 h1)

theorem seed12020 (r : Model) : Yes (asgn r) (seeds 12020) :=
  moveClause r 12020 (sparseMask 0x10001b0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 (swap r 6 1 (r.q.mono 8 6 1 h0 (swap r 1 8 h1)))

theorem seed12021 (r : Model) : Yes (asgn r) (seeds 12021) :=
  moveClause r 12021 (sparseMask 0x16101e302b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.route 8 6 1 h0 h1 h2

theorem seed12023 (r : Model) : Yes (asgn r) (seeds 12023) :=
  moveClause r 12023 (sparseMask 0x2e1d63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3933 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed12024 (r : Model) : Yes (asgn r) (seeds 12024) :=
  moveClause r 12024 (sparseMask 0x421d65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3934 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed12025 (r : Model) : Yes (asgn r) (seeds 12025) :=
  moveClause r 12025 (sparseMask 0x19a1d67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3935 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12026 (r : Model) : Yes (asgn r) (seeds 12026) :=
  moveClause r 12026 (sparseMask 0x19e1d69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3936 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12028 (r : Model) : Yes (asgn r) (seeds 12028) :=
  moveClause r 12028 (sparseMask 0x8f00980161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := pos h (eq77 r) rfl
  h2 (r.q.trans 8 6 2 h0 h1)

theorem seed12029 (r : Model) : Yes (asgn r) (seeds 12029) :=
  moveClause r 12029 (sparseMask 0x76007d0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 (swap r 6 2 (r.q.mono 8 6 2 h0 (swap r 2 8 h1)))

theorem seed12030 (r : Model) : Yes (asgn r) (seeds 12030) :=
  moveClause r 12030 (sparseMask 0x16102f703bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.route 8 6 2 h0 h1 h2

theorem seed12032 (r : Model) : Yes (asgn r) (seeds 12032) :=
  moveClause r 12032 (sparseMask 0x8c1d6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3937 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed12033 (r : Model) : Yes (asgn r) (seeds 12033) :=
  moveClause r 12033 (sparseMask 0x941d6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3938 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed12034 (r : Model) : Yes (asgn r) (seeds 12034) :=
  moveClause r 12034 (sparseMask 0x1761d6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3938 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12035 (r : Model) : Yes (asgn r) (seeds 12035) :=
  moveClause r 12035 (sparseMask 0x9c1d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3939 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed12036 (r : Model) : Yes (asgn r) (seeds 12036) :=
  moveClause r 12036 (sparseMask 0x19a1d6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3939 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed12037 (r : Model) : Yes (asgn r) (seeds 12037) :=
  moveClause r 12037 (sparseMask 0xa01d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3940 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed12038 (r : Model) : Yes (asgn r) (seeds 12038) :=
  moveClause r 12038 (sparseMask 0x19e1d71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3940 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed12040 (r : Model) : Yes (asgn r) (seeds 12040) :=
  moveClause r 12040 (sparseMask 0xc900d20161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := pos h (eq106 r) rfl
  h2 (r.q.trans 8 6 3 h0 h1)

theorem seed12041 (r : Model) : Yes (asgn r) (seeds 12041) :=
  moveClause r 12041 (sparseMask 0xb000b70161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 (swap r 6 3 (r.q.mono 8 6 3 h0 (swap r 3 8 h1)))

theorem seed12042 (r : Model) : Yes (asgn r) (seeds 12042) :=
  moveClause r 12042 (sparseMask 0x161040504c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq516 r) rfl
  r.q.route 8 6 3 h0 h1 h2

theorem seed12044 (r : Model) : Yes (asgn r) (seeds 12044) :=
  moveClause r 12044 (sparseMask 0xc61d73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3941 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed12045 (r : Model) : Yes (asgn r) (seeds 12045) :=
  moveClause r 12045 (sparseMask 0x1761d75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3942 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12046 (r : Model) : Yes (asgn r) (seeds 12046) :=
  moveClause r 12046 (sparseMask 0xd61d77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3943 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed12047 (r : Model) : Yes (asgn r) (seeds 12047) :=
  moveClause r 12047 (sparseMask 0xda1d79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3944 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed12049 (r : Model) : Yes (asgn r) (seeds 12049) :=
  moveClause r 12049 (sparseMask 0x103010c0161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := pos h (eq135 r) rfl
  h2 (r.q.trans 8 6 4 h0 h1)

theorem seed12050 (r : Model) : Yes (asgn r) (seeds 12050) :=
  moveClause r 12050 (sparseMask 0xea00f10161) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 (swap r 6 4 (r.q.mono 8 6 4 h0 (swap r 4 8 h1)))

theorem seed12051 (r : Model) : Yes (asgn r) (seeds 12051) :=
  moveClause r 12051 (sparseMask 0x161050d05c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.route 8 6 4 h0 h1 h2

theorem seed12053 (r : Model) : Yes (asgn r) (seeds 12053) :=
  moveClause r 12053 (sparseMask 0x11b1d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3945 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed12054 (r : Model) : Yes (asgn r) (seeds 12054) :=
  moveClause r 12054 (sparseMask 0x1001d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3945 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed12055 (r : Model) : Yes (asgn r) (seeds 12055) :=
  moveClause r 12055 (sparseMask 0x1241d7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3945 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed12056 (r : Model) : Yes (asgn r) (seeds 12056) :=
  moveClause r 12056 (sparseMask 0x14b1d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3946 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed12057 (r : Model) : Yes (asgn r) (seeds 12057) :=
  moveClause r 12057 (sparseMask 0x1081d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3946 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed12058 (r : Model) : Yes (asgn r) (seeds 12058) :=
  moveClause r 12058 (sparseMask 0x1761d7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3946 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed12059 (r : Model) : Yes (asgn r) (seeds 12059) :=
  moveClause r 12059 (sparseMask 0x19a1d7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3947 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
