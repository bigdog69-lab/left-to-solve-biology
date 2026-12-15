import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9900 (r : Model) : Yes (asgn r) (seeds 9900) :=
  moveClause r 9900 (sparseMask 0x184184d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3247 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9901 (r : Model) : Yes (asgn r) (seeds 9901) :=
  moveClause r 9901 (sparseMask 0x154184f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3248 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed9902 (r : Model) : Yes (asgn r) (seeds 9902) :=
  moveClause r 9902 (sparseMask 0x188184f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3248 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9903 (r : Model) : Yes (asgn r) (seeds 9903) :=
  moveClause r 9903 (sparseMask 0x271851) (by decide +kernel) fun h =>
  let h0 := neg h (eq3249 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9904 (r : Model) : Yes (asgn r) (seeds 9904) :=
  moveClause r 9904 (sparseMask 0x1581851) (by decide +kernel) fun h =>
  let h0 := neg h (eq3249 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9905 (r : Model) : Yes (asgn r) (seeds 9905) :=
  moveClause r 9905 (sparseMask 0x18c1851) (by decide +kernel) fun h =>
  let h0 := neg h (eq3249 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9907 (r : Model) : Yes (asgn r) (seeds 9907) :=
  moveClause r 9907 (sparseMask 0x1c0037014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 ((r.q.mono 6 1 8 h0 h1))

theorem seed9908 (r : Model) : Yes (asgn r) (seeds 9908) :=
  moveClause r 9908 (sparseMask 0x3702b106f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.route 6 1 8 h0 h1 h2

theorem seed9910 (r : Model) : Yes (asgn r) (seeds 9910) :=
  moveClause r 9910 (sparseMask 0x1541853) (by decide +kernel) fun h =>
  let h0 := neg h (eq3250 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed9911 (r : Model) : Yes (asgn r) (seeds 9911) :=
  moveClause r 9911 (sparseMask 0x1a41853) (by decide +kernel) fun h =>
  let h0 := neg h (eq3250 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9912 (r : Model) : Yes (asgn r) (seeds 9912) :=
  moveClause r 9912 (sparseMask 0x1581855) (by decide +kernel) fun h =>
  let h0 := neg h (eq3251 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9913 (r : Model) : Yes (asgn r) (seeds 9913) :=
  moveClause r 9913 (sparseMask 0x1a81855) (by decide +kernel) fun h =>
  let h0 := neg h (eq3251 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9915 (r : Model) : Yes (asgn r) (seeds 9915) :=
  moveClause r 9915 (sparseMask 0x2200370153) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 ((r.q.mono 6 1 9 h0 h1))

theorem seed9916 (r : Model) : Yes (asgn r) (seeds 9916) :=
  moveClause r 9916 (sparseMask 0x3702c506f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.route 6 1 9 h0 h1 h2

theorem seed9918 (r : Model) : Yes (asgn r) (seeds 9918) :=
  moveClause r 9918 (sparseMask 0x271857) (by decide +kernel) fun h =>
  let h0 := neg h (eq3252 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9919 (r : Model) : Yes (asgn r) (seeds 9919) :=
  moveClause r 9919 (sparseMask 0x1581857) (by decide +kernel) fun h =>
  let h0 := neg h (eq3252 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9920 (r : Model) : Yes (asgn r) (seeds 9920) :=
  moveClause r 9920 (sparseMask 0x1be1857) (by decide +kernel) fun h =>
  let h0 := neg h (eq3252 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9922 (r : Model) : Yes (asgn r) (seeds 9922) :=
  moveClause r 9922 (sparseMask 0x2800370157) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq21 r) rfl
  h2 ((r.q.mono 6 1 10 h0 h1))

theorem seed9923 (r : Model) : Yes (asgn r) (seeds 9923) :=
  moveClause r 9923 (sparseMask 0x3702d506fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.route 6 1 10 h0 h1 h2

theorem seed9926 (r : Model) : Yes (asgn r) (seeds 9926) :=
  moveClause r 9926 (sparseMask 0x39006e008f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 (swap r 2 0 (r.q.mono 6 2 0 h0 (swap r 0 6 h1)))

theorem seed9927 (r : Model) : Yes (asgn r) (seeds 9927) :=
  moveClause r 9927 (sparseMask 0x6b008f0147) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 6 2 0 h0 h1 h2

theorem seed9929 (r : Model) : Yes (asgn r) (seeds 9929) :=
  moveClause r 9929 (sparseMask 0x81859) (by decide +kernel) fun h =>
  let h0 := neg h (eq3253 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed9930 (r : Model) : Yes (asgn r) (seeds 9930) :=
  moveClause r 9930 (sparseMask 0x14185b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3254 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9931 (r : Model) : Yes (asgn r) (seeds 9931) :=
  moveClause r 9931 (sparseMask 0x14c185b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3254 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9932 (r : Model) : Yes (asgn r) (seeds 9932) :=
  moveClause r 9932 (sparseMask 0x7d185d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3255 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9933 (r : Model) : Yes (asgn r) (seeds 9933) :=
  moveClause r 9933 (sparseMask 0x1a185d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3255 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9934 (r : Model) : Yes (asgn r) (seeds 9934) :=
  moveClause r 9934 (sparseMask 0x150185d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3255 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9935 (r : Model) : Yes (asgn r) (seeds 9935) :=
  moveClause r 9935 (sparseMask 0x81185f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3256 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9936 (r : Model) : Yes (asgn r) (seeds 9936) :=
  moveClause r 9936 (sparseMask 0x20185f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3256 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9937 (r : Model) : Yes (asgn r) (seeds 9937) :=
  moveClause r 9937 (sparseMask 0x154185f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3256 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9938 (r : Model) : Yes (asgn r) (seeds 9938) :=
  moveClause r 9938 (sparseMask 0x851861) (by decide +kernel) fun h =>
  let h0 := neg h (eq3257 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9939 (r : Model) : Yes (asgn r) (seeds 9939) :=
  moveClause r 9939 (sparseMask 0x261861) (by decide +kernel) fun h =>
  let h0 := neg h (eq3257 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed9940 (r : Model) : Yes (asgn r) (seeds 9940) :=
  moveClause r 9940 (sparseMask 0x1581861) (by decide +kernel) fun h =>
  let h0 := neg h (eq3257 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9942 (r : Model) : Yes (asgn r) (seeds 9942) :=
  moveClause r 9942 (sparseMask 0xf008f0206) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 6 2 1 h0 (swap r 1 6 h1)))

theorem seed9943 (r : Model) : Yes (asgn r) (seeds 9943) :=
  moveClause r 9943 (sparseMask 0x8f02030283) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 6 2 1 h0 h1 h2

theorem seed9945 (r : Model) : Yes (asgn r) (seeds 9945) :=
  moveClause r 9945 (sparseMask 0x2e1863) (by decide +kernel) fun h =>
  let h0 := neg h (eq3258 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed9946 (r : Model) : Yes (asgn r) (seeds 9946) :=
  moveClause r 9946 (sparseMask 0x421865) (by decide +kernel) fun h =>
  let h0 := neg h (eq3259 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9947 (r : Model) : Yes (asgn r) (seeds 9947) :=
  moveClause r 9947 (sparseMask 0x7d1867) (by decide +kernel) fun h =>
  let h0 := neg h (eq3260 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9948 (r : Model) : Yes (asgn r) (seeds 9948) :=
  moveClause r 9948 (sparseMask 0x4c1867) (by decide +kernel) fun h =>
  let h0 := neg h (eq3260 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9949 (r : Model) : Yes (asgn r) (seeds 9949) :=
  moveClause r 9949 (sparseMask 0x1501867) (by decide +kernel) fun h =>
  let h0 := neg h (eq3260 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9950 (r : Model) : Yes (asgn r) (seeds 9950) :=
  moveClause r 9950 (sparseMask 0x811869) (by decide +kernel) fun h =>
  let h0 := neg h (eq3261 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9951 (r : Model) : Yes (asgn r) (seeds 9951) :=
  moveClause r 9951 (sparseMask 0x561869) (by decide +kernel) fun h =>
  let h0 := neg h (eq3261 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed9952 (r : Model) : Yes (asgn r) (seeds 9952) :=
  moveClause r 9952 (sparseMask 0x1541869) (by decide +kernel) fun h =>
  let h0 := neg h (eq3261 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9953 (r : Model) : Yes (asgn r) (seeds 9953) :=
  moveClause r 9953 (sparseMask 0x5500820153186a) (by decide +kernel) fun h =>
  let h0 := pos h (eq3261 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq171 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed9954 (r : Model) : Yes (asgn r) (seeds 9954) :=
  moveClause r 9954 (sparseMask 0x85186b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3262 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9955 (r : Model) : Yes (asgn r) (seeds 9955) :=
  moveClause r 9955 (sparseMask 0x60186b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3262 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9956 (r : Model) : Yes (asgn r) (seeds 9956) :=
  moveClause r 9956 (sparseMask 0x158186b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3262 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9958 (r : Model) : Yes (asgn r) (seeds 9958) :=
  moveClause r 9958 (sparseMask 0x8f00af0336) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 6 2 3 h0 (swap r 3 6 h1)))

theorem seed9959 (r : Model) : Yes (asgn r) (seeds 9959) :=
  moveClause r 9959 (sparseMask 0x8f03370499) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 6 2 3 h0 h1 h2

theorem seed9961 (r : Model) : Yes (asgn r) (seeds 9961) :=
  moveClause r 9961 (sparseMask 0xc6186d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3263 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed9962 (r : Model) : Yes (asgn r) (seeds 9962) :=
  moveClause r 9962 (sparseMask 0x11c186d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3263 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9963 (r : Model) : Yes (asgn r) (seeds 9963) :=
  moveClause r 9963 (sparseMask 0x79186f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3264 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed9964 (r : Model) : Yes (asgn r) (seeds 9964) :=
  moveClause r 9964 (sparseMask 0x14c186f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3264 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9965 (r : Model) : Yes (asgn r) (seeds 9965) :=
  moveClause r 9965 (sparseMask 0x7d1871) (by decide +kernel) fun h =>
  let h0 := neg h (eq3265 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9966 (r : Model) : Yes (asgn r) (seeds 9966) :=
  moveClause r 9966 (sparseMask 0xd21871) (by decide +kernel) fun h =>
  let h0 := neg h (eq3265 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9967 (r : Model) : Yes (asgn r) (seeds 9967) :=
  moveClause r 9967 (sparseMask 0x1501871) (by decide +kernel) fun h =>
  let h0 := neg h (eq3265 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9968 (r : Model) : Yes (asgn r) (seeds 9968) :=
  moveClause r 9968 (sparseMask 0xd61873) (by decide +kernel) fun h =>
  let h0 := neg h (eq3266 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9969 (r : Model) : Yes (asgn r) (seeds 9969) :=
  moveClause r 9969 (sparseMask 0x1541873) (by decide +kernel) fun h =>
  let h0 := neg h (eq3266 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9970 (r : Model) : Yes (asgn r) (seeds 9970) :=
  moveClause r 9970 (sparseMask 0x851875) (by decide +kernel) fun h =>
  let h0 := neg h (eq3267 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9971 (r : Model) : Yes (asgn r) (seeds 9971) :=
  moveClause r 9971 (sparseMask 0xda1875) (by decide +kernel) fun h =>
  let h0 := neg h (eq3267 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9972 (r : Model) : Yes (asgn r) (seeds 9972) :=
  moveClause r 9972 (sparseMask 0x1581875) (by decide +kernel) fun h =>
  let h0 := neg h (eq3267 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9974 (r : Model) : Yes (asgn r) (seeds 9974) :=
  moveClause r 9974 (sparseMask 0x8f00e90358) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 6 2 4 h0 (swap r 4 6 h1)))

theorem seed9975 (r : Model) : Yes (asgn r) (seeds 9975) :=
  moveClause r 9975 (sparseMask 0x8f0359059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 6 2 4 h0 h1 h2

theorem seed9977 (r : Model) : Yes (asgn r) (seeds 9977) :=
  moveClause r 9977 (sparseMask 0x711877) (by decide +kernel) fun h =>
  let h0 := neg h (eq3268 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed9978 (r : Model) : Yes (asgn r) (seeds 9978) :=
  moveClause r 9978 (sparseMask 0x11c1877) (by decide +kernel) fun h =>
  let h0 := neg h (eq3268 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9979 (r : Model) : Yes (asgn r) (seeds 9979) :=
  moveClause r 9979 (sparseMask 0x1081879) (by decide +kernel) fun h =>
  let h0 := neg h (eq3269 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed9980 (r : Model) : Yes (asgn r) (seeds 9980) :=
  moveClause r 9980 (sparseMask 0x14c1879) (by decide +kernel) fun h =>
  let h0 := neg h (eq3269 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9981 (r : Model) : Yes (asgn r) (seeds 9981) :=
  moveClause r 9981 (sparseMask 0x7d187b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3270 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9982 (r : Model) : Yes (asgn r) (seeds 9982) :=
  moveClause r 9982 (sparseMask 0x10c187b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3270 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed9983 (r : Model) : Yes (asgn r) (seeds 9983) :=
  moveClause r 9983 (sparseMask 0x150187b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3270 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9984 (r : Model) : Yes (asgn r) (seeds 9984) :=
  moveClause r 9984 (sparseMask 0x81187d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3271 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9985 (r : Model) : Yes (asgn r) (seeds 9985) :=
  moveClause r 9985 (sparseMask 0x110187d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3271 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed9986 (r : Model) : Yes (asgn r) (seeds 9986) :=
  moveClause r 9986 (sparseMask 0x154187d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3271 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9987 (r : Model) : Yes (asgn r) (seeds 9987) :=
  moveClause r 9987 (sparseMask 0x85187f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3272 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9988 (r : Model) : Yes (asgn r) (seeds 9988) :=
  moveClause r 9988 (sparseMask 0x114187f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3272 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed9989 (r : Model) : Yes (asgn r) (seeds 9989) :=
  moveClause r 9989 (sparseMask 0x158187f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3272 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9991 (r : Model) : Yes (asgn r) (seeds 9991) :=
  moveClause r 9991 (sparseMask 0x72008f011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 ((r.q.mono 6 2 5 h0 (swap r 5 6 h1)))

theorem seed9992 (r : Model) : Yes (asgn r) (seeds 9992) :=
  moveClause r 9992 (sparseMask 0x8f03770687) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.route 6 2 5 h0 h1 h2

theorem seed9994 (r : Model) : Yes (asgn r) (seeds 9994) :=
  moveClause r 9994 (sparseMask 0x791881) (by decide +kernel) fun h =>
  let h0 := neg h (eq3273 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed9995 (r : Model) : Yes (asgn r) (seeds 9995) :=
  moveClause r 9995 (sparseMask 0x1361881) (by decide +kernel) fun h =>
  let h0 := neg h (eq3273 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed9996 (r : Model) : Yes (asgn r) (seeds 9996) :=
  moveClause r 9996 (sparseMask 0x14c1881) (by decide +kernel) fun h =>
  let h0 := neg h (eq3273 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9997 (r : Model) : Yes (asgn r) (seeds 9997) :=
  moveClause r 9997 (sparseMask 0x7d1883) (by decide +kernel) fun h =>
  let h0 := neg h (eq3274 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9998 (r : Model) : Yes (asgn r) (seeds 9998) :=
  moveClause r 9998 (sparseMask 0x13a1883) (by decide +kernel) fun h =>
  let h0 := neg h (eq3274 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed9999 (r : Model) : Yes (asgn r) (seeds 9999) :=
  moveClause r 9999 (sparseMask 0x1501883) (by decide +kernel) fun h =>
  let h0 := neg h (eq3274 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10000 (r : Model) : Yes (asgn r) (seeds 10000) :=
  moveClause r 10000 (sparseMask 0x811885) (by decide +kernel) fun h =>
  let h0 := neg h (eq3275 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10001 (r : Model) : Yes (asgn r) (seeds 10001) :=
  moveClause r 10001 (sparseMask 0x13e1885) (by decide +kernel) fun h =>
  let h0 := neg h (eq3275 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed10002 (r : Model) : Yes (asgn r) (seeds 10002) :=
  moveClause r 10002 (sparseMask 0x1541885) (by decide +kernel) fun h =>
  let h0 := neg h (eq3275 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10003 (r : Model) : Yes (asgn r) (seeds 10003) :=
  moveClause r 10003 (sparseMask 0x851887) (by decide +kernel) fun h =>
  let h0 := neg h (eq3276 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10004 (r : Model) : Yes (asgn r) (seeds 10004) :=
  moveClause r 10004 (sparseMask 0x1421887) (by decide +kernel) fun h =>
  let h0 := neg h (eq3276 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed10005 (r : Model) : Yes (asgn r) (seeds 10005) :=
  moveClause r 10005 (sparseMask 0x1581887) (by decide +kernel) fun h =>
  let h0 := neg h (eq3276 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10007 (r : Model) : Yes (asgn r) (seeds 10007) :=
  moveClause r 10007 (sparseMask 0x7a008f014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 ((r.q.mono 6 2 7 h0 h1))

theorem seed10008 (r : Model) : Yes (asgn r) (seeds 10008) :=
  moveClause r 10008 (sparseMask 0x8f03a906eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.route 6 2 7 h0 h1 h2

theorem seed10009 (r : Model) : Yes (asgn r) (seeds 10009) :=
  moveClause r 10009 (sparseMask 0x2fd03910771) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 2 7 h0 h1 h2

theorem seed10011 (r : Model) : Yes (asgn r) (seeds 10011) :=
  moveClause r 10011 (sparseMask 0x1501889) (by decide +kernel) fun h =>
  let h0 := neg h (eq3277 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed10012 (r : Model) : Yes (asgn r) (seeds 10012) :=
  moveClause r 10012 (sparseMask 0x1841889) (by decide +kernel) fun h =>
  let h0 := neg h (eq3277 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed10013 (r : Model) : Yes (asgn r) (seeds 10013) :=
  moveClause r 10013 (sparseMask 0x154188b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3278 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10014 (r : Model) : Yes (asgn r) (seeds 10014) :=
  moveClause r 10014 (sparseMask 0x188188b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3278 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed10015 (r : Model) : Yes (asgn r) (seeds 10015) :=
  moveClause r 10015 (sparseMask 0x85188d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3279 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10016 (r : Model) : Yes (asgn r) (seeds 10016) :=
  moveClause r 10016 (sparseMask 0x158188d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3279 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10017 (r : Model) : Yes (asgn r) (seeds 10017) :=
  moveClause r 10017 (sparseMask 0x18c188d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3279 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed10019 (r : Model) : Yes (asgn r) (seeds 10019) :=
  moveClause r 10019 (sparseMask 0x7e008f014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 ((r.q.mono 6 2 8 h0 h1))

theorem seed10020 (r : Model) : Yes (asgn r) (seeds 10020) :=
  moveClause r 10020 (sparseMask 0x8f03bf06f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.route 6 2 8 h0 h1 h2

theorem seed10021 (r : Model) : Yes (asgn r) (seeds 10021) :=
  moveClause r 10021 (sparseMask 0x30303910783) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 2 8 h0 h1 h2

theorem seed10023 (r : Model) : Yes (asgn r) (seeds 10023) :=
  moveClause r 10023 (sparseMask 0x81188f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3280 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed10024 (r : Model) : Yes (asgn r) (seeds 10024) :=
  moveClause r 10024 (sparseMask 0x154188f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3280 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed10025 (r : Model) : Yes (asgn r) (seeds 10025) :=
  moveClause r 10025 (sparseMask 0x1a4188f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3280 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed10026 (r : Model) : Yes (asgn r) (seeds 10026) :=
  moveClause r 10026 (sparseMask 0x851891) (by decide +kernel) fun h =>
  let h0 := neg h (eq3281 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10027 (r : Model) : Yes (asgn r) (seeds 10027) :=
  moveClause r 10027 (sparseMask 0x1581891) (by decide +kernel) fun h =>
  let h0 := neg h (eq3281 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10028 (r : Model) : Yes (asgn r) (seeds 10028) :=
  moveClause r 10028 (sparseMask 0x1a81891) (by decide +kernel) fun h =>
  let h0 := neg h (eq3281 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed10030 (r : Model) : Yes (asgn r) (seeds 10030) :=
  moveClause r 10030 (sparseMask 0x82008f0153) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 ((r.q.mono 6 2 9 h0 h1))

theorem seed10031 (r : Model) : Yes (asgn r) (seeds 10031) :=
  moveClause r 10031 (sparseMask 0x8f03d306f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.route 6 2 9 h0 h1 h2

theorem seed10033 (r : Model) : Yes (asgn r) (seeds 10033) :=
  moveClause r 10033 (sparseMask 0x851893) (by decide +kernel) fun h =>
  let h0 := neg h (eq3282 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed10034 (r : Model) : Yes (asgn r) (seeds 10034) :=
  moveClause r 10034 (sparseMask 0x1581893) (by decide +kernel) fun h =>
  let h0 := neg h (eq3282 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed10035 (r : Model) : Yes (asgn r) (seeds 10035) :=
  moveClause r 10035 (sparseMask 0x1be1893) (by decide +kernel) fun h =>
  let h0 := neg h (eq3282 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed10037 (r : Model) : Yes (asgn r) (seeds 10037) :=
  moveClause r 10037 (sparseMask 0x86008f0157) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq68 r) rfl
  h2 ((r.q.mono 6 2 10 h0 h1))

theorem seed10038 (r : Model) : Yes (asgn r) (seeds 10038) :=
  moveClause r 10038 (sparseMask 0x8f03e306fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.route 6 2 10 h0 h1 h2

theorem seed10039 (r : Model) : Yes (asgn r) (seeds 10039) :=
  moveClause r 10039 (sparseMask 0x30f0391079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq393 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.triangle 6 2 10 h0 h1 h2

theorem seed10042 (r : Model) : Yes (asgn r) (seeds 10042) :=
  moveClause r 10042 (sparseMask 0x3900a800c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 6 3 0 h0 (swap r 0 6 h1)))

theorem seed10043 (r : Model) : Yes (asgn r) (seeds 10043) :=
  moveClause r 10043 (sparseMask 0xa500c90147) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 6 3 0 h0 h1 h2

theorem seed10044 (r : Model) : Yes (asgn r) (seeds 10044) :=
  moveClause r 10044 (sparseMask 0x3b00a90499) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq86 r) rfl
  let h2 := neg h (eq31 r) rfl
  r.q.triangle 6 3 0 h0 h1 h2

theorem seed10046 (r : Model) : Yes (asgn r) (seeds 10046) :=
  moveClause r 10046 (sparseMask 0x81895) (by decide +kernel) fun h =>
  let h0 := neg h (eq3283 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed10047 (r : Model) : Yes (asgn r) (seeds 10047) :=
  moveClause r 10047 (sparseMask 0x141897) (by decide +kernel) fun h =>
  let h0 := neg h (eq3284 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed10048 (r : Model) : Yes (asgn r) (seeds 10048) :=
  moveClause r 10048 (sparseMask 0x14c1897) (by decide +kernel) fun h =>
  let h0 := neg h (eq3284 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10049 (r : Model) : Yes (asgn r) (seeds 10049) :=
  moveClause r 10049 (sparseMask 0x1a1899) (by decide +kernel) fun h =>
  let h0 := neg h (eq3285 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed10050 (r : Model) : Yes (asgn r) (seeds 10050) :=
  moveClause r 10050 (sparseMask 0x1501899) (by decide +kernel) fun h =>
  let h0 := neg h (eq3285 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10051 (r : Model) : Yes (asgn r) (seeds 10051) :=
  moveClause r 10051 (sparseMask 0xbb189b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3286 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10052 (r : Model) : Yes (asgn r) (seeds 10052) :=
  moveClause r 10052 (sparseMask 0x20189b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3286 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed10053 (r : Model) : Yes (asgn r) (seeds 10053) :=
  moveClause r 10053 (sparseMask 0x154189b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3286 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10054 (r : Model) : Yes (asgn r) (seeds 10054) :=
  moveClause r 10054 (sparseMask 0xbf189d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3287 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10055 (r : Model) : Yes (asgn r) (seeds 10055) :=
  moveClause r 10055 (sparseMask 0x26189d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3287 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed10056 (r : Model) : Yes (asgn r) (seeds 10056) :=
  moveClause r 10056 (sparseMask 0x158189d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3287 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10058 (r : Model) : Yes (asgn r) (seeds 10058) :=
  moveClause r 10058 (sparseMask 0xf00c90228) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 6 3 1 h0 (swap r 1 6 h1)))

theorem seed10059 (r : Model) : Yes (asgn r) (seeds 10059) :=
  moveClause r 10059 (sparseMask 0xc902250283) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 6 3 1 h0 h1 h2

theorem seed10060 (r : Model) : Yes (asgn r) (seeds 10060) :=
  moveClause r 10060 (sparseMask 0x1e302290499) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq278 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.triangle 6 3 1 h0 h1 h2

theorem seed10062 (r : Model) : Yes (asgn r) (seeds 10062) :=
  moveClause r 10062 (sparseMask 0x2e189f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3288 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed10063 (r : Model) : Yes (asgn r) (seeds 10063) :=
  moveClause r 10063 (sparseMask 0x4218a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3289 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed10064 (r : Model) : Yes (asgn r) (seeds 10064) :=
  moveClause r 10064 (sparseMask 0x14c18a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3289 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed10065 (r : Model) : Yes (asgn r) (seeds 10065) :=
  moveClause r 10065 (sparseMask 0x4c18a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3290 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10066 (r : Model) : Yes (asgn r) (seeds 10066) :=
  moveClause r 10066 (sparseMask 0x15018a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3290 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed10067 (r : Model) : Yes (asgn r) (seeds 10067) :=
  moveClause r 10067 (sparseMask 0xbb18a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3291 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed10068 (r : Model) : Yes (asgn r) (seeds 10068) :=
  moveClause r 10068 (sparseMask 0x5618a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3291 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10069 (r : Model) : Yes (asgn r) (seeds 10069) :=
  moveClause r 10069 (sparseMask 0x15418a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3291 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed10070 (r : Model) : Yes (asgn r) (seeds 10070) :=
  moveClause r 10070 (sparseMask 0x5500bc015318a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq3291 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq171 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed10071 (r : Model) : Yes (asgn r) (seeds 10071) :=
  moveClause r 10071 (sparseMask 0xbf18a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3292 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed10072 (r : Model) : Yes (asgn r) (seeds 10072) :=
  moveClause r 10072 (sparseMask 0x6018a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3292 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10073 (r : Model) : Yes (asgn r) (seeds 10073) :=
  moveClause r 10073 (sparseMask 0x15818a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3292 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed10075 (r : Model) : Yes (asgn r) (seeds 10075) :=
  moveClause r 10075 (sparseMask 0x7500c90336) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 6 3 2 h0 (swap r 2 6 h1)))

theorem seed10076 (r : Model) : Yes (asgn r) (seeds 10076) :=
  moveClause r 10076 (sparseMask 0xc903330391) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 6 3 2 h0 h1 h2

theorem seed10078 (r : Model) : Yes (asgn r) (seeds 10078) :=
  moveClause r 10078 (sparseMask 0x8c18a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3293 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10079 (r : Model) : Yes (asgn r) (seeds 10079) :=
  moveClause r 10079 (sparseMask 0x11c18a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3293 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
