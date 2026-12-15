import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed900 (r : Model) : Yes (asgn r) (seeds 900) :=
  moveClause r 900 (sparseMask 0x260313) (by decide +kernel) fun h =>
  let h0 := neg h (eq395 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed901 (r : Model) : Yes (asgn r) (seeds 901) :=
  moveClause r 901 (sparseMask 0x3120313) (by decide +kernel) fun h =>
  let h0 := neg h (eq395 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed902 (r : Model) : Yes (asgn r) (seeds 902) :=
  moveClause r 902 (sparseMask 0x2503110314) (by decide +kernel) fun h =>
  let h0 := pos h (eq395 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed903 (r : Model) : Yes (asgn r) (seeds 903) :=
  moveClause r 903 (sparseMask 0x3130315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq395 r) rfl
  h0.1 h1

theorem seed904 (r : Model) : Yes (asgn r) (seeds 904) :=
  moveClause r 904 (sparseMask 0x30d0315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq392 r) rfl
  h0.2.1 h1

theorem seed905 (r : Model) : Yes (asgn r) (seeds 905) :=
  moveClause r 905 (sparseMask 0x3070315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq389 r) rfl
  h0.2.2.1 h1

theorem seed906 (r : Model) : Yes (asgn r) (seeds 906) :=
  moveClause r 906 (sparseMask 0x3010315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq386 r) rfl
  h0.2.2.2.1 h1

theorem seed907 (r : Model) : Yes (asgn r) (seeds 907) :=
  moveClause r 907 (sparseMask 0x2fb0315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq383 r) rfl
  h0.2.2.2.2.1 h1

theorem seed908 (r : Model) : Yes (asgn r) (seeds 908) :=
  moveClause r 908 (sparseMask 0x2f50315) (by decide +kernel) fun h =>
  let h0 := neg h (eq396 r) rfl
  let h1 := neg h (eq380 r) rfl
  h0.2.2.2.2.2 h1

theorem seed909 (r : Model) : Yes (asgn r) (seeds 909) :=
  moveClause r 909 (sparseMask 0x2f602fc03020308030e03140316) (by decide +kernel) fun h =>
  let h0 := pos h (eq396 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq386 r) rfl
  let h5 := pos h (eq383 r) rfl
  let h6 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed910 (r : Model) : Yes (asgn r) (seeds 910) :=
  moveClause r 910 (sparseMask 0x6f0316) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := pos h (eq396 r) rfl
  h1 ⟨(fun x : q395 r => r.q.back 2 0 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q392 r => r.q.back 2 0 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q389 r => r.q.back 2 0 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q386 r => r.q.back 2 0 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩),(fun x : q383 r => r.q.back 2 0 6 h0 x.1 ⟨(swap r 2 6 x.2.2),x.2.1⟩),(fun x : q380 r => r.q.back 2 0 5 h0 x.1 ⟨(swap r 2 5 x.2.2),x.2.1⟩)⟩

theorem seed911 (r : Model) : Yes (asgn r) (seeds 911) :=
  moveClause r 911 (sparseMask 0x2060207) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 (swap r 2 1 (r.q.sub 2 1 h0))

theorem seed912 (r : Model) : Yes (asgn r) (seeds 912) :=
  moveClause r 912 (sparseMask 0x2030207) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq259 r) rfl
  r.q.asymm 2 1 h0 h1

theorem seed913 (r : Model) : Yes (asgn r) (seeds 913) :=
  moveClause r 913 (sparseMask 0xa0317) (by decide +kernel) fun h =>
  let h0 := neg h (eq397 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.1

theorem seed914 (r : Model) : Yes (asgn r) (seeds 914) :=
  moveClause r 914 (sparseMask 0x8c0317) (by decide +kernel) fun h =>
  let h0 := neg h (eq397 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2

theorem seed915 (r : Model) : Yes (asgn r) (seeds 915) :=
  moveClause r 915 (sparseMask 0x9008b0318) (by decide +kernel) fun h =>
  let h0 := pos h (eq397 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := neg h (eq71 r) rfl
  h0 ⟨h1,h2⟩

theorem seed916 (r : Model) : Yes (asgn r) (seeds 916) :=
  moveClause r 916 (sparseMask 0x100319) (by decide +kernel) fun h =>
  let h0 := neg h (eq398 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.1

theorem seed917 (r : Model) : Yes (asgn r) (seeds 917) :=
  moveClause r 917 (sparseMask 0x900319) (by decide +kernel) fun h =>
  let h0 := neg h (eq398 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2

theorem seed918 (r : Model) : Yes (asgn r) (seeds 918) :=
  moveClause r 918 (sparseMask 0xf008f031a) (by decide +kernel) fun h =>
  let h0 := pos h (eq398 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := neg h (eq73 r) rfl
  h0 ⟨h1,h2⟩

theorem seed919 (r : Model) : Yes (asgn r) (seeds 919) :=
  moveClause r 919 (sparseMask 0x16031b) (by decide +kernel) fun h =>
  let h0 := neg h (eq399 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.1

theorem seed920 (r : Model) : Yes (asgn r) (seeds 920) :=
  moveClause r 920 (sparseMask 0x94031b) (by decide +kernel) fun h =>
  let h0 := neg h (eq399 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2

theorem seed921 (r : Model) : Yes (asgn r) (seeds 921) :=
  moveClause r 921 (sparseMask 0x150093031c) (by decide +kernel) fun h =>
  let h0 := pos h (eq399 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := neg h (eq75 r) rfl
  h0 ⟨h1,h2⟩

theorem seed922 (r : Model) : Yes (asgn r) (seeds 922) :=
  moveClause r 922 (sparseMask 0x1c031d) (by decide +kernel) fun h =>
  let h0 := neg h (eq400 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed923 (r : Model) : Yes (asgn r) (seeds 923) :=
  moveClause r 923 (sparseMask 0x98031d) (by decide +kernel) fun h =>
  let h0 := neg h (eq400 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2

theorem seed924 (r : Model) : Yes (asgn r) (seeds 924) :=
  moveClause r 924 (sparseMask 0x1b0097031e) (by decide +kernel) fun h =>
  let h0 := pos h (eq400 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq77 r) rfl
  h0 ⟨h1,h2⟩

theorem seed925 (r : Model) : Yes (asgn r) (seeds 925) :=
  moveClause r 925 (sparseMask 0x22031f) (by decide +kernel) fun h =>
  let h0 := neg h (eq401 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed926 (r : Model) : Yes (asgn r) (seeds 926) :=
  moveClause r 926 (sparseMask 0x9c031f) (by decide +kernel) fun h =>
  let h0 := neg h (eq401 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2

theorem seed927 (r : Model) : Yes (asgn r) (seeds 927) :=
  moveClause r 927 (sparseMask 0x21009b0320) (by decide +kernel) fun h =>
  let h0 := pos h (eq401 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq79 r) rfl
  h0 ⟨h1,h2⟩

theorem seed928 (r : Model) : Yes (asgn r) (seeds 928) :=
  moveClause r 928 (sparseMask 0x280321) (by decide +kernel) fun h =>
  let h0 := neg h (eq402 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed929 (r : Model) : Yes (asgn r) (seeds 929) :=
  moveClause r 929 (sparseMask 0xa00321) (by decide +kernel) fun h =>
  let h0 := neg h (eq402 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2

theorem seed930 (r : Model) : Yes (asgn r) (seeds 930) :=
  moveClause r 930 (sparseMask 0x27009f0322) (by decide +kernel) fun h =>
  let h0 := pos h (eq402 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq81 r) rfl
  h0 ⟨h1,h2⟩

theorem seed931 (r : Model) : Yes (asgn r) (seeds 931) :=
  moveClause r 931 (sparseMask 0x3210323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq402 r) rfl
  h0.1 h1

theorem seed932 (r : Model) : Yes (asgn r) (seeds 932) :=
  moveClause r 932 (sparseMask 0x31f0323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq401 r) rfl
  h0.2.1 h1

theorem seed933 (r : Model) : Yes (asgn r) (seeds 933) :=
  moveClause r 933 (sparseMask 0x31d0323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq400 r) rfl
  h0.2.2.1 h1

theorem seed934 (r : Model) : Yes (asgn r) (seeds 934) :=
  moveClause r 934 (sparseMask 0x31b0323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq399 r) rfl
  h0.2.2.2.1 h1

theorem seed935 (r : Model) : Yes (asgn r) (seeds 935) :=
  moveClause r 935 (sparseMask 0x3190323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq398 r) rfl
  h0.2.2.2.2.1 h1

theorem seed936 (r : Model) : Yes (asgn r) (seeds 936) :=
  moveClause r 936 (sparseMask 0x3170323) (by decide +kernel) fun h =>
  let h0 := neg h (eq403 r) rfl
  let h1 := neg h (eq397 r) rfl
  h0.2.2.2.2.2 h1

theorem seed937 (r : Model) : Yes (asgn r) (seeds 937) :=
  moveClause r 937 (sparseMask 0x318031a031c031e032003220324) (by decide +kernel) fun h =>
  let h0 := pos h (eq403 r) rfl
  let h1 := pos h (eq402 r) rfl
  let h2 := pos h (eq401 r) rfl
  let h3 := pos h (eq400 r) rfl
  let h4 := pos h (eq399 r) rfl
  let h5 := pos h (eq398 r) rfl
  let h6 := pos h (eq397 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed938 (r : Model) : Yes (asgn r) (seeds 938) :=
  moveClause r 938 (sparseMask 0x2070324) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := pos h (eq403 r) rfl
  h1 ⟨(fun x : q402 r => r.q.forward 2 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q401 r => r.q.forward 2 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q400 r => r.q.forward 2 1 8 h0 x.2 (swap r 1 8 x.1)),(fun x : q399 r => r.q.forward 2 1 7 h0 x.2 (swap r 1 7 x.1)),(fun x : q398 r => r.q.forward 2 1 6 h0 x.2 (swap r 1 6 x.1)),(fun x : q397 r => r.q.forward 2 1 5 h0 x.2 (swap r 1 5 x.1))⟩

theorem seed939 (r : Model) : Yes (asgn r) (seeds 939) :=
  moveClause r 939 (sparseMask 0x2e0325) (by decide +kernel) fun h =>
  let h0 := neg h (eq404 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed940 (r : Model) : Yes (asgn r) (seeds 940) :=
  moveClause r 940 (sparseMask 0x2f40325) (by decide +kernel) fun h =>
  let h0 := neg h (eq404 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.2

theorem seed941 (r : Model) : Yes (asgn r) (seeds 941) :=
  moveClause r 941 (sparseMask 0x2d02f30326) (by decide +kernel) fun h =>
  let h0 := pos h (eq404 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq379 r) rfl
  h0 ⟨h1,h2⟩

theorem seed942 (r : Model) : Yes (asgn r) (seeds 942) :=
  moveClause r 942 (sparseMask 0x380327) (by decide +kernel) fun h =>
  let h0 := neg h (eq405 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed943 (r : Model) : Yes (asgn r) (seeds 943) :=
  moveClause r 943 (sparseMask 0x2fa0327) (by decide +kernel) fun h =>
  let h0 := neg h (eq405 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.2

theorem seed944 (r : Model) : Yes (asgn r) (seeds 944) :=
  moveClause r 944 (sparseMask 0x3702f90328) (by decide +kernel) fun h =>
  let h0 := pos h (eq405 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed945 (r : Model) : Yes (asgn r) (seeds 945) :=
  moveClause r 945 (sparseMask 0x420329) (by decide +kernel) fun h =>
  let h0 := neg h (eq406 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed946 (r : Model) : Yes (asgn r) (seeds 946) :=
  moveClause r 946 (sparseMask 0x3000329) (by decide +kernel) fun h =>
  let h0 := neg h (eq406 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed947 (r : Model) : Yes (asgn r) (seeds 947) :=
  moveClause r 947 (sparseMask 0x4102ff032a) (by decide +kernel) fun h =>
  let h0 := pos h (eq406 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed948 (r : Model) : Yes (asgn r) (seeds 948) :=
  moveClause r 948 (sparseMask 0x4c032b) (by decide +kernel) fun h =>
  let h0 := neg h (eq407 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed949 (r : Model) : Yes (asgn r) (seeds 949) :=
  moveClause r 949 (sparseMask 0x306032b) (by decide +kernel) fun h =>
  let h0 := neg h (eq407 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed950 (r : Model) : Yes (asgn r) (seeds 950) :=
  moveClause r 950 (sparseMask 0x4b0305032c) (by decide +kernel) fun h =>
  let h0 := pos h (eq407 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed951 (r : Model) : Yes (asgn r) (seeds 951) :=
  moveClause r 951 (sparseMask 0x56032d) (by decide +kernel) fun h =>
  let h0 := neg h (eq408 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed952 (r : Model) : Yes (asgn r) (seeds 952) :=
  moveClause r 952 (sparseMask 0x30c032d) (by decide +kernel) fun h =>
  let h0 := neg h (eq408 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed953 (r : Model) : Yes (asgn r) (seeds 953) :=
  moveClause r 953 (sparseMask 0x55030b032e) (by decide +kernel) fun h =>
  let h0 := pos h (eq408 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed954 (r : Model) : Yes (asgn r) (seeds 954) :=
  moveClause r 954 (sparseMask 0x60032f) (by decide +kernel) fun h =>
  let h0 := neg h (eq409 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed955 (r : Model) : Yes (asgn r) (seeds 955) :=
  moveClause r 955 (sparseMask 0x312032f) (by decide +kernel) fun h =>
  let h0 := neg h (eq409 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed956 (r : Model) : Yes (asgn r) (seeds 956) :=
  moveClause r 956 (sparseMask 0x5f03110330) (by decide +kernel) fun h =>
  let h0 := pos h (eq409 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed957 (r : Model) : Yes (asgn r) (seeds 957) :=
  moveClause r 957 (sparseMask 0x32f0331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq409 r) rfl
  h0.1 h1

theorem seed958 (r : Model) : Yes (asgn r) (seeds 958) :=
  moveClause r 958 (sparseMask 0x32d0331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq408 r) rfl
  h0.2.1 h1

theorem seed959 (r : Model) : Yes (asgn r) (seeds 959) :=
  moveClause r 959 (sparseMask 0x32b0331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq407 r) rfl
  h0.2.2.1 h1

theorem seed960 (r : Model) : Yes (asgn r) (seeds 960) :=
  moveClause r 960 (sparseMask 0x3290331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq406 r) rfl
  h0.2.2.2.1 h1

theorem seed961 (r : Model) : Yes (asgn r) (seeds 961) :=
  moveClause r 961 (sparseMask 0x3270331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq405 r) rfl
  h0.2.2.2.2.1 h1

theorem seed962 (r : Model) : Yes (asgn r) (seeds 962) :=
  moveClause r 962 (sparseMask 0x3250331) (by decide +kernel) fun h =>
  let h0 := neg h (eq410 r) rfl
  let h1 := neg h (eq404 r) rfl
  h0.2.2.2.2.2 h1

theorem seed963 (r : Model) : Yes (asgn r) (seeds 963) :=
  moveClause r 963 (sparseMask 0x3260328032a032c032e03300332) (by decide +kernel) fun h =>
  let h0 := pos h (eq410 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq406 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed964 (r : Model) : Yes (asgn r) (seeds 964) :=
  moveClause r 964 (sparseMask 0x2070332) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := pos h (eq410 r) rfl
  h1 ⟨(fun x : q409 r => r.q.back 2 1 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q408 r => r.q.back 2 1 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q407 r => r.q.back 2 1 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q406 r => r.q.back 2 1 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩),(fun x : q405 r => r.q.back 2 1 6 h0 x.1 ⟨(swap r 2 6 x.2.2),x.2.1⟩),(fun x : q404 r => r.q.back 2 1 5 h0 x.1 ⟨(swap r 2 5 x.2.2),x.2.1⟩)⟩

theorem seed965 (r : Model) : Yes (asgn r) (seeds 965) :=
  moveClause r 965 (sparseMask 0x3330336) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 ((r.q.sub 2 3 h0))

theorem seed966 (r : Model) : Yes (asgn r) (seeds 966) :=
  moveClause r 966 (sparseMask 0x3330337) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := neg h (eq413 r) rfl
  r.q.asymm 2 3 h0 h1

theorem seed967 (r : Model) : Yes (asgn r) (seeds 967) :=
  moveClause r 967 (sparseMask 0x8c0339) (by decide +kernel) fun h =>
  let h0 := neg h (eq414 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed968 (r : Model) : Yes (asgn r) (seeds 968) :=
  moveClause r 968 (sparseMask 0xac0339) (by decide +kernel) fun h =>
  let h0 := neg h (eq414 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed969 (r : Model) : Yes (asgn r) (seeds 969) :=
  moveClause r 969 (sparseMask 0x8b00ab033a) (by decide +kernel) fun h =>
  let h0 := pos h (eq414 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed970 (r : Model) : Yes (asgn r) (seeds 970) :=
  moveClause r 970 (sparseMask 0x90033b) (by decide +kernel) fun h =>
  let h0 := neg h (eq415 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed971 (r : Model) : Yes (asgn r) (seeds 971) :=
  moveClause r 971 (sparseMask 0xb0033b) (by decide +kernel) fun h =>
  let h0 := neg h (eq415 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed972 (r : Model) : Yes (asgn r) (seeds 972) :=
  moveClause r 972 (sparseMask 0x8f00af033c) (by decide +kernel) fun h =>
  let h0 := pos h (eq415 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed973 (r : Model) : Yes (asgn r) (seeds 973) :=
  moveClause r 973 (sparseMask 0x94033d) (by decide +kernel) fun h =>
  let h0 := neg h (eq416 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed974 (r : Model) : Yes (asgn r) (seeds 974) :=
  moveClause r 974 (sparseMask 0xb4033d) (by decide +kernel) fun h =>
  let h0 := neg h (eq416 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed975 (r : Model) : Yes (asgn r) (seeds 975) :=
  moveClause r 975 (sparseMask 0x9300b3033e) (by decide +kernel) fun h =>
  let h0 := pos h (eq416 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed976 (r : Model) : Yes (asgn r) (seeds 976) :=
  moveClause r 976 (sparseMask 0x98033f) (by decide +kernel) fun h =>
  let h0 := neg h (eq417 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed977 (r : Model) : Yes (asgn r) (seeds 977) :=
  moveClause r 977 (sparseMask 0xb8033f) (by decide +kernel) fun h =>
  let h0 := neg h (eq417 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed978 (r : Model) : Yes (asgn r) (seeds 978) :=
  moveClause r 978 (sparseMask 0x9700b70340) (by decide +kernel) fun h =>
  let h0 := pos h (eq417 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed979 (r : Model) : Yes (asgn r) (seeds 979) :=
  moveClause r 979 (sparseMask 0x9c0341) (by decide +kernel) fun h =>
  let h0 := neg h (eq418 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed980 (r : Model) : Yes (asgn r) (seeds 980) :=
  moveClause r 980 (sparseMask 0xbc0341) (by decide +kernel) fun h =>
  let h0 := neg h (eq418 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed981 (r : Model) : Yes (asgn r) (seeds 981) :=
  moveClause r 981 (sparseMask 0x9b00bb0342) (by decide +kernel) fun h =>
  let h0 := pos h (eq418 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed982 (r : Model) : Yes (asgn r) (seeds 982) :=
  moveClause r 982 (sparseMask 0xa00343) (by decide +kernel) fun h =>
  let h0 := neg h (eq419 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed983 (r : Model) : Yes (asgn r) (seeds 983) :=
  moveClause r 983 (sparseMask 0xc00343) (by decide +kernel) fun h =>
  let h0 := neg h (eq419 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed984 (r : Model) : Yes (asgn r) (seeds 984) :=
  moveClause r 984 (sparseMask 0x9f00bf0344) (by decide +kernel) fun h =>
  let h0 := pos h (eq419 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed985 (r : Model) : Yes (asgn r) (seeds 985) :=
  moveClause r 985 (sparseMask 0x3430345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq419 r) rfl
  h0.1 h1

theorem seed986 (r : Model) : Yes (asgn r) (seeds 986) :=
  moveClause r 986 (sparseMask 0x3410345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq418 r) rfl
  h0.2.1 h1

theorem seed987 (r : Model) : Yes (asgn r) (seeds 987) :=
  moveClause r 987 (sparseMask 0x33f0345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq417 r) rfl
  h0.2.2.1 h1

theorem seed988 (r : Model) : Yes (asgn r) (seeds 988) :=
  moveClause r 988 (sparseMask 0x33d0345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq416 r) rfl
  h0.2.2.2.1 h1

theorem seed989 (r : Model) : Yes (asgn r) (seeds 989) :=
  moveClause r 989 (sparseMask 0x33b0345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq415 r) rfl
  h0.2.2.2.2.1 h1

theorem seed990 (r : Model) : Yes (asgn r) (seeds 990) :=
  moveClause r 990 (sparseMask 0x3390345) (by decide +kernel) fun h =>
  let h0 := neg h (eq420 r) rfl
  let h1 := neg h (eq414 r) rfl
  h0.2.2.2.2.2 h1

theorem seed991 (r : Model) : Yes (asgn r) (seeds 991) :=
  moveClause r 991 (sparseMask 0x33a033c033e0340034203440346) (by decide +kernel) fun h =>
  let h0 := pos h (eq420 r) rfl
  let h1 := pos h (eq419 r) rfl
  let h2 := pos h (eq418 r) rfl
  let h3 := pos h (eq417 r) rfl
  let h4 := pos h (eq416 r) rfl
  let h5 := pos h (eq415 r) rfl
  let h6 := pos h (eq414 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed992 (r : Model) : Yes (asgn r) (seeds 992) :=
  moveClause r 992 (sparseMask 0x3330346) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := pos h (eq420 r) rfl
  h1 ⟨(fun x : q419 r => r.q.forward 2 3 10 h0 x.1 (swap r 3 10 x.2)),(fun x : q418 r => r.q.forward 2 3 9 h0 x.1 (swap r 3 9 x.2)),(fun x : q417 r => r.q.forward 2 3 8 h0 x.1 (swap r 3 8 x.2)),(fun x : q416 r => r.q.forward 2 3 7 h0 x.1 (swap r 3 7 x.2)),(fun x : q415 r => r.q.forward 2 3 6 h0 x.1 (swap r 3 6 x.2)),(fun x : q414 r => r.q.forward 2 3 5 h0 x.1 (swap r 3 5 x.2))⟩

theorem seed993 (r : Model) : Yes (asgn r) (seeds 993) :=
  moveClause r 993 (sparseMask 0xc60347) (by decide +kernel) fun h =>
  let h0 := neg h (eq421 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed994 (r : Model) : Yes (asgn r) (seeds 994) :=
  moveClause r 994 (sparseMask 0x2f40347) (by decide +kernel) fun h =>
  let h0 := neg h (eq421 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.2

theorem seed995 (r : Model) : Yes (asgn r) (seeds 995) :=
  moveClause r 995 (sparseMask 0xc502f30348) (by decide +kernel) fun h =>
  let h0 := pos h (eq421 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq379 r) rfl
  h0 ⟨h1,h2⟩

theorem seed996 (r : Model) : Yes (asgn r) (seeds 996) :=
  moveClause r 996 (sparseMask 0xca0349) (by decide +kernel) fun h =>
  let h0 := neg h (eq422 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed997 (r : Model) : Yes (asgn r) (seeds 997) :=
  moveClause r 997 (sparseMask 0x2fa0349) (by decide +kernel) fun h =>
  let h0 := neg h (eq422 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.2

theorem seed998 (r : Model) : Yes (asgn r) (seeds 998) :=
  moveClause r 998 (sparseMask 0xc902f9034a) (by decide +kernel) fun h =>
  let h0 := pos h (eq422 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed999 (r : Model) : Yes (asgn r) (seeds 999) :=
  moveClause r 999 (sparseMask 0xce034b) (by decide +kernel) fun h =>
  let h0 := neg h (eq423 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1000 (r : Model) : Yes (asgn r) (seeds 1000) :=
  moveClause r 1000 (sparseMask 0x300034b) (by decide +kernel) fun h =>
  let h0 := neg h (eq423 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed1001 (r : Model) : Yes (asgn r) (seeds 1001) :=
  moveClause r 1001 (sparseMask 0xcd02ff034c) (by decide +kernel) fun h =>
  let h0 := pos h (eq423 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1002 (r : Model) : Yes (asgn r) (seeds 1002) :=
  moveClause r 1002 (sparseMask 0xd2034d) (by decide +kernel) fun h =>
  let h0 := neg h (eq424 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1003 (r : Model) : Yes (asgn r) (seeds 1003) :=
  moveClause r 1003 (sparseMask 0x306034d) (by decide +kernel) fun h =>
  let h0 := neg h (eq424 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed1004 (r : Model) : Yes (asgn r) (seeds 1004) :=
  moveClause r 1004 (sparseMask 0xd10305034e) (by decide +kernel) fun h =>
  let h0 := pos h (eq424 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1005 (r : Model) : Yes (asgn r) (seeds 1005) :=
  moveClause r 1005 (sparseMask 0xd6034f) (by decide +kernel) fun h =>
  let h0 := neg h (eq425 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1006 (r : Model) : Yes (asgn r) (seeds 1006) :=
  moveClause r 1006 (sparseMask 0x30c034f) (by decide +kernel) fun h =>
  let h0 := neg h (eq425 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1007 (r : Model) : Yes (asgn r) (seeds 1007) :=
  moveClause r 1007 (sparseMask 0xd5030b0350) (by decide +kernel) fun h =>
  let h0 := pos h (eq425 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1008 (r : Model) : Yes (asgn r) (seeds 1008) :=
  moveClause r 1008 (sparseMask 0xda0351) (by decide +kernel) fun h =>
  let h0 := neg h (eq426 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1009 (r : Model) : Yes (asgn r) (seeds 1009) :=
  moveClause r 1009 (sparseMask 0x3120351) (by decide +kernel) fun h =>
  let h0 := neg h (eq426 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1010 (r : Model) : Yes (asgn r) (seeds 1010) :=
  moveClause r 1010 (sparseMask 0xd903110352) (by decide +kernel) fun h =>
  let h0 := pos h (eq426 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1011 (r : Model) : Yes (asgn r) (seeds 1011) :=
  moveClause r 1011 (sparseMask 0x3510353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq426 r) rfl
  h0.1 h1

theorem seed1012 (r : Model) : Yes (asgn r) (seeds 1012) :=
  moveClause r 1012 (sparseMask 0x34f0353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq425 r) rfl
  h0.2.1 h1

theorem seed1013 (r : Model) : Yes (asgn r) (seeds 1013) :=
  moveClause r 1013 (sparseMask 0x34d0353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq424 r) rfl
  h0.2.2.1 h1

theorem seed1014 (r : Model) : Yes (asgn r) (seeds 1014) :=
  moveClause r 1014 (sparseMask 0x34b0353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq423 r) rfl
  h0.2.2.2.1 h1

theorem seed1015 (r : Model) : Yes (asgn r) (seeds 1015) :=
  moveClause r 1015 (sparseMask 0x3490353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq422 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1016 (r : Model) : Yes (asgn r) (seeds 1016) :=
  moveClause r 1016 (sparseMask 0x3470353) (by decide +kernel) fun h =>
  let h0 := neg h (eq427 r) rfl
  let h1 := neg h (eq421 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1017 (r : Model) : Yes (asgn r) (seeds 1017) :=
  moveClause r 1017 (sparseMask 0x348034a034c034e035003520354) (by decide +kernel) fun h =>
  let h0 := pos h (eq427 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq423 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1018 (r : Model) : Yes (asgn r) (seeds 1018) :=
  moveClause r 1018 (sparseMask 0x3330354) (by decide +kernel) fun h =>
  let h0 := neg h (eq411 r) rfl
  let h1 := pos h (eq427 r) rfl
  h1 ⟨(fun x : q426 r => r.q.back 2 3 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q425 r => r.q.back 2 3 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q424 r => r.q.back 2 3 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q423 r => r.q.back 2 3 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩),(fun x : q422 r => r.q.back 2 3 6 h0 x.1 ⟨(swap r 2 6 x.2.2),x.2.1⟩),(fun x : q421 r => r.q.back 2 3 5 h0 x.1 ⟨(swap r 2 5 x.2.2),x.2.1⟩)⟩

theorem seed1019 (r : Model) : Yes (asgn r) (seeds 1019) :=
  moveClause r 1019 (sparseMask 0x3550358) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 ((r.q.sub 2 4 h0))

theorem seed1020 (r : Model) : Yes (asgn r) (seeds 1020) :=
  moveClause r 1020 (sparseMask 0x3550359) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := neg h (eq430 r) rfl
  r.q.asymm 2 4 h0 h1

theorem seed1021 (r : Model) : Yes (asgn r) (seeds 1021) :=
  moveClause r 1021 (sparseMask 0x8c035b) (by decide +kernel) fun h =>
  let h0 := neg h (eq431 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1022 (r : Model) : Yes (asgn r) (seeds 1022) :=
  moveClause r 1022 (sparseMask 0xe6035b) (by decide +kernel) fun h =>
  let h0 := neg h (eq431 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2

theorem seed1023 (r : Model) : Yes (asgn r) (seeds 1023) :=
  moveClause r 1023 (sparseMask 0x8b00e5035c) (by decide +kernel) fun h =>
  let h0 := pos h (eq431 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1024 (r : Model) : Yes (asgn r) (seeds 1024) :=
  moveClause r 1024 (sparseMask 0x90035d) (by decide +kernel) fun h =>
  let h0 := neg h (eq432 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1025 (r : Model) : Yes (asgn r) (seeds 1025) :=
  moveClause r 1025 (sparseMask 0xea035d) (by decide +kernel) fun h =>
  let h0 := neg h (eq432 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed1026 (r : Model) : Yes (asgn r) (seeds 1026) :=
  moveClause r 1026 (sparseMask 0x8f00e9035e) (by decide +kernel) fun h =>
  let h0 := pos h (eq432 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1027 (r : Model) : Yes (asgn r) (seeds 1027) :=
  moveClause r 1027 (sparseMask 0x94035f) (by decide +kernel) fun h =>
  let h0 := neg h (eq433 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1028 (r : Model) : Yes (asgn r) (seeds 1028) :=
  moveClause r 1028 (sparseMask 0xee035f) (by decide +kernel) fun h =>
  let h0 := neg h (eq433 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed1029 (r : Model) : Yes (asgn r) (seeds 1029) :=
  moveClause r 1029 (sparseMask 0x9300ed0360) (by decide +kernel) fun h =>
  let h0 := pos h (eq433 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1030 (r : Model) : Yes (asgn r) (seeds 1030) :=
  moveClause r 1030 (sparseMask 0x980361) (by decide +kernel) fun h =>
  let h0 := neg h (eq434 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1031 (r : Model) : Yes (asgn r) (seeds 1031) :=
  moveClause r 1031 (sparseMask 0xf20361) (by decide +kernel) fun h =>
  let h0 := neg h (eq434 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed1032 (r : Model) : Yes (asgn r) (seeds 1032) :=
  moveClause r 1032 (sparseMask 0x9700f10362) (by decide +kernel) fun h =>
  let h0 := pos h (eq434 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1033 (r : Model) : Yes (asgn r) (seeds 1033) :=
  moveClause r 1033 (sparseMask 0x9c0363) (by decide +kernel) fun h =>
  let h0 := neg h (eq435 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1034 (r : Model) : Yes (asgn r) (seeds 1034) :=
  moveClause r 1034 (sparseMask 0xf60363) (by decide +kernel) fun h =>
  let h0 := neg h (eq435 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed1035 (r : Model) : Yes (asgn r) (seeds 1035) :=
  moveClause r 1035 (sparseMask 0x9b00f50364) (by decide +kernel) fun h =>
  let h0 := pos h (eq435 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1036 (r : Model) : Yes (asgn r) (seeds 1036) :=
  moveClause r 1036 (sparseMask 0xa00365) (by decide +kernel) fun h =>
  let h0 := neg h (eq436 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1037 (r : Model) : Yes (asgn r) (seeds 1037) :=
  moveClause r 1037 (sparseMask 0xfa0365) (by decide +kernel) fun h =>
  let h0 := neg h (eq436 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed1038 (r : Model) : Yes (asgn r) (seeds 1038) :=
  moveClause r 1038 (sparseMask 0x9f00f90366) (by decide +kernel) fun h =>
  let h0 := pos h (eq436 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1039 (r : Model) : Yes (asgn r) (seeds 1039) :=
  moveClause r 1039 (sparseMask 0x3650367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq436 r) rfl
  h0.1 h1

theorem seed1040 (r : Model) : Yes (asgn r) (seeds 1040) :=
  moveClause r 1040 (sparseMask 0x3630367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq435 r) rfl
  h0.2.1 h1

theorem seed1041 (r : Model) : Yes (asgn r) (seeds 1041) :=
  moveClause r 1041 (sparseMask 0x3610367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq434 r) rfl
  h0.2.2.1 h1

theorem seed1042 (r : Model) : Yes (asgn r) (seeds 1042) :=
  moveClause r 1042 (sparseMask 0x35f0367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq433 r) rfl
  h0.2.2.2.1 h1

theorem seed1043 (r : Model) : Yes (asgn r) (seeds 1043) :=
  moveClause r 1043 (sparseMask 0x35d0367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq432 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1044 (r : Model) : Yes (asgn r) (seeds 1044) :=
  moveClause r 1044 (sparseMask 0x35b0367) (by decide +kernel) fun h =>
  let h0 := neg h (eq437 r) rfl
  let h1 := neg h (eq431 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1045 (r : Model) : Yes (asgn r) (seeds 1045) :=
  moveClause r 1045 (sparseMask 0x35c035e03600362036403660368) (by decide +kernel) fun h =>
  let h0 := pos h (eq437 r) rfl
  let h1 := pos h (eq436 r) rfl
  let h2 := pos h (eq435 r) rfl
  let h3 := pos h (eq434 r) rfl
  let h4 := pos h (eq433 r) rfl
  let h5 := pos h (eq432 r) rfl
  let h6 := pos h (eq431 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1046 (r : Model) : Yes (asgn r) (seeds 1046) :=
  moveClause r 1046 (sparseMask 0x3550368) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := pos h (eq437 r) rfl
  h1 ⟨(fun x : q436 r => r.q.forward 2 4 10 h0 x.1 (swap r 4 10 x.2)),(fun x : q435 r => r.q.forward 2 4 9 h0 x.1 (swap r 4 9 x.2)),(fun x : q434 r => r.q.forward 2 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q433 r => r.q.forward 2 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q432 r => r.q.forward 2 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q431 r => r.q.forward 2 4 5 h0 x.1 (swap r 4 5 x.2))⟩

theorem seed1047 (r : Model) : Yes (asgn r) (seeds 1047) :=
  moveClause r 1047 (sparseMask 0x1000369) (by decide +kernel) fun h =>
  let h0 := neg h (eq438 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed1048 (r : Model) : Yes (asgn r) (seeds 1048) :=
  moveClause r 1048 (sparseMask 0x2f40369) (by decide +kernel) fun h =>
  let h0 := neg h (eq438 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.2

theorem seed1049 (r : Model) : Yes (asgn r) (seeds 1049) :=
  moveClause r 1049 (sparseMask 0xff02f3036a) (by decide +kernel) fun h =>
  let h0 := pos h (eq438 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq379 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1050 (r : Model) : Yes (asgn r) (seeds 1050) :=
  moveClause r 1050 (sparseMask 0x104036b) (by decide +kernel) fun h =>
  let h0 := neg h (eq439 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed1051 (r : Model) : Yes (asgn r) (seeds 1051) :=
  moveClause r 1051 (sparseMask 0x2fa036b) (by decide +kernel) fun h =>
  let h0 := neg h (eq439 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.2

theorem seed1052 (r : Model) : Yes (asgn r) (seeds 1052) :=
  moveClause r 1052 (sparseMask 0x10302f9036c) (by decide +kernel) fun h =>
  let h0 := pos h (eq439 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1053 (r : Model) : Yes (asgn r) (seeds 1053) :=
  moveClause r 1053 (sparseMask 0x108036d) (by decide +kernel) fun h =>
  let h0 := neg h (eq440 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed1054 (r : Model) : Yes (asgn r) (seeds 1054) :=
  moveClause r 1054 (sparseMask 0x300036d) (by decide +kernel) fun h =>
  let h0 := neg h (eq440 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed1055 (r : Model) : Yes (asgn r) (seeds 1055) :=
  moveClause r 1055 (sparseMask 0x10702ff036e) (by decide +kernel) fun h =>
  let h0 := pos h (eq440 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1056 (r : Model) : Yes (asgn r) (seeds 1056) :=
  moveClause r 1056 (sparseMask 0x10c036f) (by decide +kernel) fun h =>
  let h0 := neg h (eq441 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed1057 (r : Model) : Yes (asgn r) (seeds 1057) :=
  moveClause r 1057 (sparseMask 0x306036f) (by decide +kernel) fun h =>
  let h0 := neg h (eq441 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed1058 (r : Model) : Yes (asgn r) (seeds 1058) :=
  moveClause r 1058 (sparseMask 0x10b03050370) (by decide +kernel) fun h =>
  let h0 := pos h (eq441 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1059 (r : Model) : Yes (asgn r) (seeds 1059) :=
  moveClause r 1059 (sparseMask 0x1100371) (by decide +kernel) fun h =>
  let h0 := neg h (eq442 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed1060 (r : Model) : Yes (asgn r) (seeds 1060) :=
  moveClause r 1060 (sparseMask 0x30c0371) (by decide +kernel) fun h =>
  let h0 := neg h (eq442 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1061 (r : Model) : Yes (asgn r) (seeds 1061) :=
  moveClause r 1061 (sparseMask 0x10f030b0372) (by decide +kernel) fun h =>
  let h0 := pos h (eq442 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1062 (r : Model) : Yes (asgn r) (seeds 1062) :=
  moveClause r 1062 (sparseMask 0x1140373) (by decide +kernel) fun h =>
  let h0 := neg h (eq443 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed1063 (r : Model) : Yes (asgn r) (seeds 1063) :=
  moveClause r 1063 (sparseMask 0x3120373) (by decide +kernel) fun h =>
  let h0 := neg h (eq443 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1064 (r : Model) : Yes (asgn r) (seeds 1064) :=
  moveClause r 1064 (sparseMask 0x11303110374) (by decide +kernel) fun h =>
  let h0 := pos h (eq443 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1065 (r : Model) : Yes (asgn r) (seeds 1065) :=
  moveClause r 1065 (sparseMask 0x3730375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq443 r) rfl
  h0.1 h1

theorem seed1066 (r : Model) : Yes (asgn r) (seeds 1066) :=
  moveClause r 1066 (sparseMask 0x3710375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq442 r) rfl
  h0.2.1 h1

theorem seed1067 (r : Model) : Yes (asgn r) (seeds 1067) :=
  moveClause r 1067 (sparseMask 0x36f0375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq441 r) rfl
  h0.2.2.1 h1

theorem seed1068 (r : Model) : Yes (asgn r) (seeds 1068) :=
  moveClause r 1068 (sparseMask 0x36d0375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq440 r) rfl
  h0.2.2.2.1 h1

theorem seed1069 (r : Model) : Yes (asgn r) (seeds 1069) :=
  moveClause r 1069 (sparseMask 0x36b0375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq439 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1070 (r : Model) : Yes (asgn r) (seeds 1070) :=
  moveClause r 1070 (sparseMask 0x3690375) (by decide +kernel) fun h =>
  let h0 := neg h (eq444 r) rfl
  let h1 := neg h (eq438 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1071 (r : Model) : Yes (asgn r) (seeds 1071) :=
  moveClause r 1071 (sparseMask 0x36a036c036e0370037203740376) (by decide +kernel) fun h =>
  let h0 := pos h (eq444 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq440 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1072 (r : Model) : Yes (asgn r) (seeds 1072) :=
  moveClause r 1072 (sparseMask 0x3550376) (by decide +kernel) fun h =>
  let h0 := neg h (eq428 r) rfl
  let h1 := pos h (eq444 r) rfl
  h1 ⟨(fun x : q443 r => r.q.back 2 4 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q442 r => r.q.back 2 4 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q441 r => r.q.back 2 4 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q440 r => r.q.back 2 4 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩),(fun x : q439 r => r.q.back 2 4 6 h0 x.1 ⟨(swap r 2 6 x.2.2),x.2.1⟩),(fun x : q438 r => r.q.back 2 4 5 h0 x.1 ⟨(swap r 2 5 x.2.2),x.2.1⟩)⟩

theorem seed1073 (r : Model) : Yes (asgn r) (seeds 1073) :=
  moveClause r 1073 (sparseMask 0x7202f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 ((r.q.sub 2 5 h0))

theorem seed1074 (r : Model) : Yes (asgn r) (seeds 1074) :=
  moveClause r 1074 (sparseMask 0x2f10377) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := neg h (eq445 r) rfl
  r.q.asymm 2 5 h0 h1

theorem seed1075 (r : Model) : Yes (asgn r) (seeds 1075) :=
  moveClause r 1075 (sparseMask 0x900379) (by decide +kernel) fun h =>
  let h0 := neg h (eq446 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1076 (r : Model) : Yes (asgn r) (seeds 1076) :=
  moveClause r 1076 (sparseMask 0x11c0379) (by decide +kernel) fun h =>
  let h0 := neg h (eq446 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed1077 (r : Model) : Yes (asgn r) (seeds 1077) :=
  moveClause r 1077 (sparseMask 0x8f011b037a) (by decide +kernel) fun h =>
  let h0 := pos h (eq446 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1078 (r : Model) : Yes (asgn r) (seeds 1078) :=
  moveClause r 1078 (sparseMask 0x94037b) (by decide +kernel) fun h =>
  let h0 := neg h (eq447 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1079 (r : Model) : Yes (asgn r) (seeds 1079) :=
  moveClause r 1079 (sparseMask 0x120037b) (by decide +kernel) fun h =>
  let h0 := neg h (eq447 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

end ElevenFiveSAT
