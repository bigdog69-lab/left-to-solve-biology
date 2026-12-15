import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed13861 (r : Model) : Yes (asgn r) (seeds 13861) :=
  moveClause r 13861 (sparseMask 0x11f219b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4531 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed13862 (r : Model) : Yes (asgn r) (seeds 13862) :=
  moveClause r 13862 (sparseMask 0x100219b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4531 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13863 (r : Model) : Yes (asgn r) (seeds 13863) :=
  moveClause r 13863 (sparseMask 0x12c219b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4531 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13864 (r : Model) : Yes (asgn r) (seeds 13864) :=
  moveClause r 13864 (sparseMask 0x14b219d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4532 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed13865 (r : Model) : Yes (asgn r) (seeds 13865) :=
  moveClause r 13865 (sparseMask 0x104219d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4532 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13866 (r : Model) : Yes (asgn r) (seeds 13866) :=
  moveClause r 13866 (sparseMask 0x158219d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4532 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13867 (r : Model) : Yes (asgn r) (seeds 13867) :=
  moveClause r 13867 (sparseMask 0x10c219f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4533 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed13868 (r : Model) : Yes (asgn r) (seeds 13868) :=
  moveClause r 13868 (sparseMask 0x19e219f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4533 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13869 (r : Model) : Yes (asgn r) (seeds 13869) :=
  moveClause r 13869 (sparseMask 0x17921a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4534 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed13870 (r : Model) : Yes (asgn r) (seeds 13870) :=
  moveClause r 13870 (sparseMask 0x11021a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4534 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13871 (r : Model) : Yes (asgn r) (seeds 13871) :=
  moveClause r 13871 (sparseMask 0x1b821a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4534 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13873 (r : Model) : Yes (asgn r) (seeds 13873) :=
  moveClause r 13873 (sparseMask 0x1350142018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := pos h (eq162 r) rfl
  h2 (r.q.trans 10 7 5 h0 h1)

theorem seed13874 (r : Model) : Yes (asgn r) (seeds 13874) :=
  moveClause r 13874 (sparseMask 0x120012b018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq145 r) rfl
  h2 (swap r 7 5 (r.q.mono 10 7 5 h0 (swap r 5 10 h1)))

theorem seed13875 (r : Model) : Yes (asgn r) (seeds 13875) :=
  moveClause r 13875 (sparseMask 0x18b060d06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq776 r) rfl
  r.q.route 10 7 5 h0 h1 h2

theorem seed13877 (r : Model) : Yes (asgn r) (seeds 13877) :=
  moveClause r 13877 (sparseMask 0x15821a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4535 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13878 (r : Model) : Yes (asgn r) (seeds 13878) :=
  moveClause r 13878 (sparseMask 0x19e21a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4536 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13879 (r : Model) : Yes (asgn r) (seeds 13879) :=
  moveClause r 13879 (sparseMask 0x1b821a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4537 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13881 (r : Model) : Yes (asgn r) (seeds 13881) :=
  moveClause r 13881 (sparseMask 0x15d016a018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := pos h (eq182 r) rfl
  h2 (r.q.trans 10 7 6 h0 h1)

theorem seed13882 (r : Model) : Yes (asgn r) (seeds 13882) :=
  moveClause r 13882 (sparseMask 0x14c0157018b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq167 r) rfl
  h2 (swap r 7 6 (r.q.mono 10 7 6 h0 (swap r 6 10 h1)))

theorem seed13883 (r : Model) : Yes (asgn r) (seeds 13883) :=
  moveClause r 13883 (sparseMask 0x18b06eb079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq887 r) rfl
  r.q.route 10 7 6 h0 h1 h2

theorem seed13885 (r : Model) : Yes (asgn r) (seeds 13885) :=
  moveClause r 13885 (sparseMask 0x19e21a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4538 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed13886 (r : Model) : Yes (asgn r) (seeds 13886) :=
  moveClause r 13886 (sparseMask 0x1b821ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4539 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13888 (r : Model) : Yes (asgn r) (seeds 13888) :=
  moveClause r 13888 (sparseMask 0x176018b019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq188 r) rfl
  h2 ((r.q.mono 10 7 8 h0 (swap r 8 10 h1)))

theorem seed13889 (r : Model) : Yes (asgn r) (seeds 13889) :=
  moveClause r 13889 (sparseMask 0x18b083f08f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.route 10 7 8 h0 h1 h2

theorem seed13891 (r : Model) : Yes (asgn r) (seeds 13891) :=
  moveClause r 13891 (sparseMask 0x1a421ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4540 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.1

theorem seed13892 (r : Model) : Yes (asgn r) (seeds 13892) :=
  moveClause r 13892 (sparseMask 0x1b821ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4540 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13894 (r : Model) : Yes (asgn r) (seeds 13894) :=
  moveClause r 13894 (sparseMask 0x17a018b01b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq190 r) rfl
  h2 ((r.q.mono 10 7 9 h0 (swap r 9 10 h1)))

theorem seed13895 (r : Model) : Yes (asgn r) (seeds 13895) :=
  moveClause r 13895 (sparseMask 0x18b084d096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.route 10 7 9 h0 h1 h2

theorem seed13898 (r : Model) : Yes (asgn r) (seeds 13898) :=
  moveClause r 13898 (sparseMask 0x4e006101a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 (swap r 8 0 (r.q.mono 10 8 0 h0 (swap r 0 10 h1)))

theorem seed13899 (r : Model) : Yes (asgn r) (seeds 13899) :=
  moveClause r 13899 (sparseMask 0x4f01a701c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq41 r) rfl
  r.q.route 10 8 0 h0 h1 h2

theorem seed13901 (r : Model) : Yes (asgn r) (seeds 13901) :=
  moveClause r 13901 (sparseMask 0x4b006001a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := pos h (eq49 r) rfl
  h2 (r.q.trans 10 8 1 h0 h1)

theorem seed13902 (r : Model) : Yes (asgn r) (seeds 13902) :=
  moveClause r 13902 (sparseMask 0x1c002701a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 (swap r 8 1 (r.q.mono 10 8 1 h0 (swap r 1 10 h1)))

theorem seed13904 (r : Model) : Yes (asgn r) (seeds 13904) :=
  moveClause r 13904 (sparseMask 0x2e21af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4545 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13905 (r : Model) : Yes (asgn r) (seeds 13905) :=
  moveClause r 13905 (sparseMask 0x3821b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4546 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13906 (r : Model) : Yes (asgn r) (seeds 13906) :=
  moveClause r 13906 (sparseMask 0x4221b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4547 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13907 (r : Model) : Yes (asgn r) (seeds 13907) :=
  moveClause r 13907 (sparseMask 0x5621b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4548 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed13908 (r : Model) : Yes (asgn r) (seeds 13908) :=
  moveClause r 13908 (sparseMask 0x1b821b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4548 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13910 (r : Model) : Yes (asgn r) (seeds 13910) :=
  moveClause r 13910 (sparseMask 0x9700a001a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := pos h (eq81 r) rfl
  h2 (r.q.trans 10 8 2 h0 h1)

theorem seed13911 (r : Model) : Yes (asgn r) (seeds 13911) :=
  moveClause r 13911 (sparseMask 0x7e008501a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 (swap r 8 2 (r.q.mono 10 8 2 h0 (swap r 2 10 h1)))

theorem seed13912 (r : Model) : Yes (asgn r) (seeds 13912) :=
  moveClause r 13912 (sparseMask 0x1a7030303e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq387 r) rfl
  r.q.route 10 8 2 h0 h1 h2

theorem seed13914 (r : Model) : Yes (asgn r) (seeds 13914) :=
  moveClause r 13914 (sparseMask 0x8c21b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4549 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13915 (r : Model) : Yes (asgn r) (seeds 13915) :=
  moveClause r 13915 (sparseMask 0x12c21b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4549 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13916 (r : Model) : Yes (asgn r) (seeds 13916) :=
  moveClause r 13916 (sparseMask 0x9021b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4550 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13917 (r : Model) : Yes (asgn r) (seeds 13917) :=
  moveClause r 13917 (sparseMask 0x15821b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4550 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13918 (r : Model) : Yes (asgn r) (seeds 13918) :=
  moveClause r 13918 (sparseMask 0x9421bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4551 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed13919 (r : Model) : Yes (asgn r) (seeds 13919) :=
  moveClause r 13919 (sparseMask 0x17e21bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4551 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13920 (r : Model) : Yes (asgn r) (seeds 13920) :=
  moveClause r 13920 (sparseMask 0x9c21bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4552 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed13921 (r : Model) : Yes (asgn r) (seeds 13921) :=
  moveClause r 13921 (sparseMask 0x1b821bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4552 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13923 (r : Model) : Yes (asgn r) (seeds 13923) :=
  moveClause r 13923 (sparseMask 0xd100da01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := pos h (eq110 r) rfl
  h2 (r.q.trans 10 8 3 h0 h1)

theorem seed13924 (r : Model) : Yes (asgn r) (seeds 13924) :=
  moveClause r 13924 (sparseMask 0xb800bf01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 (swap r 8 3 (r.q.mono 10 8 3 h0 (swap r 3 10 h1)))

theorem seed13925 (r : Model) : Yes (asgn r) (seeds 13925) :=
  moveClause r 13925 (sparseMask 0x1a7041104eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq522 r) rfl
  r.q.route 10 8 3 h0 h1 h2

theorem seed13927 (r : Model) : Yes (asgn r) (seeds 13927) :=
  moveClause r 13927 (sparseMask 0x12321bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4553 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13928 (r : Model) : Yes (asgn r) (seeds 13928) :=
  moveClause r 13928 (sparseMask 0xc621bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4553 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed13929 (r : Model) : Yes (asgn r) (seeds 13929) :=
  moveClause r 13929 (sparseMask 0x12c21bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4553 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13930 (r : Model) : Yes (asgn r) (seeds 13930) :=
  moveClause r 13930 (sparseMask 0x14f21c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4554 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed13931 (r : Model) : Yes (asgn r) (seeds 13931) :=
  moveClause r 13931 (sparseMask 0xca21c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4554 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed13932 (r : Model) : Yes (asgn r) (seeds 13932) :=
  moveClause r 13932 (sparseMask 0x15821c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4554 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13933 (r : Model) : Yes (asgn r) (seeds 13933) :=
  moveClause r 13933 (sparseMask 0x17521c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4555 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed13934 (r : Model) : Yes (asgn r) (seeds 13934) :=
  moveClause r 13934 (sparseMask 0xce21c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4555 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed13935 (r : Model) : Yes (asgn r) (seeds 13935) :=
  moveClause r 13935 (sparseMask 0x17e21c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4555 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13936 (r : Model) : Yes (asgn r) (seeds 13936) :=
  moveClause r 13936 (sparseMask 0x19921c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4556 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed13937 (r : Model) : Yes (asgn r) (seeds 13937) :=
  moveClause r 13937 (sparseMask 0xd621c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4556 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed13938 (r : Model) : Yes (asgn r) (seeds 13938) :=
  moveClause r 13938 (sparseMask 0x1b821c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4556 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13940 (r : Model) : Yes (asgn r) (seeds 13940) :=
  moveClause r 13940 (sparseMask 0x10b011401a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := pos h (eq139 r) rfl
  h2 (r.q.trans 10 8 4 h0 h1)

theorem seed13941 (r : Model) : Yes (asgn r) (seeds 13941) :=
  moveClause r 13941 (sparseMask 0xf200f901a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 (swap r 8 4 (r.q.mono 10 8 4 h0 (swap r 4 10 h1)))

theorem seed13942 (r : Model) : Yes (asgn r) (seeds 13942) :=
  moveClause r 13942 (sparseMask 0x1a7051905ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq654 r) rfl
  r.q.route 10 8 4 h0 h1 h2

theorem seed13944 (r : Model) : Yes (asgn r) (seeds 13944) :=
  moveClause r 13944 (sparseMask 0x12321c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4557 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed13945 (r : Model) : Yes (asgn r) (seeds 13945) :=
  moveClause r 13945 (sparseMask 0x10021c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4557 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed13946 (r : Model) : Yes (asgn r) (seeds 13946) :=
  moveClause r 13946 (sparseMask 0x12c21c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4557 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13947 (r : Model) : Yes (asgn r) (seeds 13947) :=
  moveClause r 13947 (sparseMask 0x10421c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4558 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed13948 (r : Model) : Yes (asgn r) (seeds 13948) :=
  moveClause r 13948 (sparseMask 0x15821c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4558 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed13949 (r : Model) : Yes (asgn r) (seeds 13949) :=
  moveClause r 13949 (sparseMask 0x10821cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4559 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed13950 (r : Model) : Yes (asgn r) (seeds 13950) :=
  moveClause r 13950 (sparseMask 0x17e21cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4559 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13951 (r : Model) : Yes (asgn r) (seeds 13951) :=
  moveClause r 13951 (sparseMask 0x11021cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4560 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed13952 (r : Model) : Yes (asgn r) (seeds 13952) :=
  moveClause r 13952 (sparseMask 0x1b821cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4560 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13954 (r : Model) : Yes (asgn r) (seeds 13954) :=
  moveClause r 13954 (sparseMask 0x139014201a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := pos h (eq162 r) rfl
  h2 (r.q.trans 10 8 5 h0 h1)

theorem seed13955 (r : Model) : Yes (asgn r) (seeds 13955) :=
  moveClause r 13955 (sparseMask 0x124012b01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 (swap r 8 5 (r.q.mono 10 8 5 h0 (swap r 5 10 h1)))

theorem seed13956 (r : Model) : Yes (asgn r) (seeds 13956) :=
  moveClause r 13956 (sparseMask 0x1a7061306d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq779 r) rfl
  r.q.route 10 8 5 h0 h1 h2

theorem seed13958 (r : Model) : Yes (asgn r) (seeds 13958) :=
  moveClause r 13958 (sparseMask 0x161016a01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := pos h (eq182 r) rfl
  h2 (r.q.trans 10 8 6 h0 h1)

theorem seed13959 (r : Model) : Yes (asgn r) (seeds 13959) :=
  moveClause r 13959 (sparseMask 0x150015701a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq169 r) rfl
  h2 (swap r 8 6 (r.q.mono 10 8 6 h0 (swap r 6 10 h1)))

theorem seed13960 (r : Model) : Yes (asgn r) (seeds 13960) :=
  moveClause r 13960 (sparseMask 0x1a706f1079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq890 r) rfl
  r.q.route 10 8 6 h0 h1 h2

theorem seed13962 (r : Model) : Yes (asgn r) (seeds 13962) :=
  moveClause r 13962 (sparseMask 0x15e21cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4564 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed13963 (r : Model) : Yes (asgn r) (seeds 13963) :=
  moveClause r 13963 (sparseMask 0x17e21cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4564 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed13964 (r : Model) : Yes (asgn r) (seeds 13964) :=
  moveClause r 13964 (sparseMask 0x16621d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4565 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed13965 (r : Model) : Yes (asgn r) (seeds 13965) :=
  moveClause r 13965 (sparseMask 0x1b821d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4565 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13967 (r : Model) : Yes (asgn r) (seeds 13967) :=
  moveClause r 13967 (sparseMask 0x183018c01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := pos h (eq199 r) rfl
  h2 (r.q.trans 10 8 7 h0 h1)

theorem seed13968 (r : Model) : Yes (asgn r) (seeds 13968) :=
  moveClause r 13968 (sparseMask 0x176017d01a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq188 r) rfl
  h2 (swap r 8 7 (r.q.mono 10 8 7 h0 (swap r 7 10 h1)))

theorem seed13969 (r : Model) : Yes (asgn r) (seeds 13969) :=
  moveClause r 13969 (sparseMask 0x1a707b90857) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq990 r) rfl
  r.q.route 10 8 7 h0 h1 h2

theorem seed13971 (r : Model) : Yes (asgn r) (seeds 13971) :=
  moveClause r 13971 (sparseMask 0x19921d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4566 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed13972 (r : Model) : Yes (asgn r) (seeds 13972) :=
  moveClause r 13972 (sparseMask 0x18821d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4566 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed13973 (r : Model) : Yes (asgn r) (seeds 13973) :=
  moveClause r 13973 (sparseMask 0x1b821d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4566 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2.2

theorem seed13975 (r : Model) : Yes (asgn r) (seeds 13975) :=
  moveClause r 13975 (sparseMask 0x19a01a701b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq221 r) rfl
  let h2 := pos h (eq206 r) rfl
  h2 ((r.q.mono 10 8 9 h0 (swap r 9 10 h1)))

theorem seed13976 (r : Model) : Yes (asgn r) (seeds 13976) :=
  moveClause r 13976 (sparseMask 0x1a708f1096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq1146 r) rfl
  r.q.route 10 8 9 h0 h1 h2

theorem seed13979 (r : Model) : Yes (asgn r) (seeds 13979) :=
  moveClause r 13979 (sparseMask 0x58006101bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 (swap r 9 0 (r.q.mono 10 9 0 h0 (swap r 0 10 h1)))

theorem seed13980 (r : Model) : Yes (asgn r) (seeds 13980) :=
  moveClause r 13980 (sparseMask 0x5901bd01c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq226 r) rfl
  let h2 := neg h (eq46 r) rfl
  r.q.route 10 9 0 h0 h1 h2

theorem seed13982 (r : Model) : Yes (asgn r) (seeds 13982) :=
  moveClause r 13982 (sparseMask 0x55006001bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := pos h (eq49 r) rfl
  h2 (r.q.trans 10 9 1 h0 h1)

theorem seed13983 (r : Model) : Yes (asgn r) (seeds 13983) :=
  moveClause r 13983 (sparseMask 0x22002701bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 (swap r 9 1 (r.q.mono 10 9 1 h0 (swap r 1 10 h1)))

theorem seed13984 (r : Model) : Yes (asgn r) (seeds 13984) :=
  moveClause r 13984 (sparseMask 0x1bd01f502d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq364 r) rfl
  let h2 := neg h (eq252 r) rfl
  r.q.route 10 9 1 h0 h1 h2

theorem seed13986 (r : Model) : Yes (asgn r) (seeds 13986) :=
  moveClause r 13986 (sparseMask 0x2e21d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4571 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed13987 (r : Model) : Yes (asgn r) (seeds 13987) :=
  moveClause r 13987 (sparseMask 0x3821d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4572 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed13988 (r : Model) : Yes (asgn r) (seeds 13988) :=
  moveClause r 13988 (sparseMask 0x4221d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4573 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed13989 (r : Model) : Yes (asgn r) (seeds 13989) :=
  moveClause r 13989 (sparseMask 0x4c21db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4574 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed13991 (r : Model) : Yes (asgn r) (seeds 13991) :=
  moveClause r 13991 (sparseMask 0x9b00a001bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := pos h (eq81 r) rfl
  h2 (r.q.trans 10 9 2 h0 h1)

theorem seed13992 (r : Model) : Yes (asgn r) (seeds 13992) :=
  moveClause r 13992 (sparseMask 0x82008501bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 (swap r 9 2 (r.q.mono 10 9 2 h0 (swap r 2 10 h1)))

theorem seed13993 (r : Model) : Yes (asgn r) (seeds 13993) :=
  moveClause r 13993 (sparseMask 0x1bd030903e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq390 r) rfl
  r.q.route 10 9 2 h0 h1 h2

theorem seed13994 (r : Model) : Yes (asgn r) (seeds 13994) :=
  moveClause r 13994 (sparseMask 0x30f03d3096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1209 r) rfl
  let h1 := neg h (eq491 r) rfl
  let h2 := neg h (eq393 r) rfl
  r.q.triangle 10 9 2 h0 h1 h2

theorem seed13996 (r : Model) : Yes (asgn r) (seeds 13996) :=
  moveClause r 13996 (sparseMask 0x8c21dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4575 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed13997 (r : Model) : Yes (asgn r) (seeds 13997) :=
  moveClause r 13997 (sparseMask 0x12c21dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4575 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed13998 (r : Model) : Yes (asgn r) (seeds 13998) :=
  moveClause r 13998 (sparseMask 0x9021df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4576 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed13999 (r : Model) : Yes (asgn r) (seeds 13999) :=
  moveClause r 13999 (sparseMask 0x15821df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4576 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed14000 (r : Model) : Yes (asgn r) (seeds 14000) :=
  moveClause r 14000 (sparseMask 0x9421e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4577 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed14001 (r : Model) : Yes (asgn r) (seeds 14001) :=
  moveClause r 14001 (sparseMask 0x17e21e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4577 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed14002 (r : Model) : Yes (asgn r) (seeds 14002) :=
  moveClause r 14002 (sparseMask 0x19921e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4578 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed14003 (r : Model) : Yes (asgn r) (seeds 14003) :=
  moveClause r 14003 (sparseMask 0x9821e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4578 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed14004 (r : Model) : Yes (asgn r) (seeds 14004) :=
  moveClause r 14004 (sparseMask 0x19e21e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4578 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed14006 (r : Model) : Yes (asgn r) (seeds 14006) :=
  moveClause r 14006 (sparseMask 0xd500da01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := pos h (eq110 r) rfl
  h2 (r.q.trans 10 9 3 h0 h1)

theorem seed14007 (r : Model) : Yes (asgn r) (seeds 14007) :=
  moveClause r 14007 (sparseMask 0xbc00bf01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 (swap r 9 3 (r.q.mono 10 9 3 h0 (swap r 3 10 h1)))

theorem seed14008 (r : Model) : Yes (asgn r) (seeds 14008) :=
  moveClause r 14008 (sparseMask 0x1bd041704eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq525 r) rfl
  r.q.route 10 9 3 h0 h1 h2

theorem seed14010 (r : Model) : Yes (asgn r) (seeds 14010) :=
  moveClause r 14010 (sparseMask 0xc621e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4579 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed14011 (r : Model) : Yes (asgn r) (seeds 14011) :=
  moveClause r 14011 (sparseMask 0x15321e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4580 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed14012 (r : Model) : Yes (asgn r) (seeds 14012) :=
  moveClause r 14012 (sparseMask 0xca21e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4580 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed14013 (r : Model) : Yes (asgn r) (seeds 14013) :=
  moveClause r 14013 (sparseMask 0x15821e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4580 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed14014 (r : Model) : Yes (asgn r) (seeds 14014) :=
  moveClause r 14014 (sparseMask 0x17e21e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4581 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed14015 (r : Model) : Yes (asgn r) (seeds 14015) :=
  moveClause r 14015 (sparseMask 0xd221eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4582 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed14016 (r : Model) : Yes (asgn r) (seeds 14016) :=
  moveClause r 14016 (sparseMask 0x19e21eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4582 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed14018 (r : Model) : Yes (asgn r) (seeds 14018) :=
  moveClause r 14018 (sparseMask 0x10f011401bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := pos h (eq139 r) rfl
  h2 (r.q.trans 10 9 4 h0 h1)

theorem seed14019 (r : Model) : Yes (asgn r) (seeds 14019) :=
  moveClause r 14019 (sparseMask 0xf600f901bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 (swap r 9 4 (r.q.mono 10 9 4 h0 (swap r 4 10 h1)))

theorem seed14020 (r : Model) : Yes (asgn r) (seeds 14020) :=
  moveClause r 14020 (sparseMask 0x1bd051f05ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq657 r) rfl
  r.q.route 10 9 4 h0 h1 h2

theorem seed14022 (r : Model) : Yes (asgn r) (seeds 14022) :=
  moveClause r 14022 (sparseMask 0x12721ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4583 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed14023 (r : Model) : Yes (asgn r) (seeds 14023) :=
  moveClause r 14023 (sparseMask 0x10021ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4583 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed14024 (r : Model) : Yes (asgn r) (seeds 14024) :=
  moveClause r 14024 (sparseMask 0x12c21ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4583 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed14025 (r : Model) : Yes (asgn r) (seeds 14025) :=
  moveClause r 14025 (sparseMask 0x10421ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4584 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed14026 (r : Model) : Yes (asgn r) (seeds 14026) :=
  moveClause r 14026 (sparseMask 0x15821ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4584 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed14027 (r : Model) : Yes (asgn r) (seeds 14027) :=
  moveClause r 14027 (sparseMask 0x10821f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4585 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed14028 (r : Model) : Yes (asgn r) (seeds 14028) :=
  moveClause r 14028 (sparseMask 0x17e21f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4585 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed14029 (r : Model) : Yes (asgn r) (seeds 14029) :=
  moveClause r 14029 (sparseMask 0x10c21f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4586 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed14030 (r : Model) : Yes (asgn r) (seeds 14030) :=
  moveClause r 14030 (sparseMask 0x19e21f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4586 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed14032 (r : Model) : Yes (asgn r) (seeds 14032) :=
  moveClause r 14032 (sparseMask 0x13d014201bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := pos h (eq162 r) rfl
  h2 (r.q.trans 10 9 5 h0 h1)

theorem seed14033 (r : Model) : Yes (asgn r) (seeds 14033) :=
  moveClause r 14033 (sparseMask 0x128012b01bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq149 r) rfl
  h2 (swap r 9 5 (r.q.mono 10 9 5 h0 (swap r 5 10 h1)))

theorem seed14034 (r : Model) : Yes (asgn r) (seeds 14034) :=
  moveClause r 14034 (sparseMask 0x1bd061906d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq224 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq782 r) rfl
  r.q.route 10 9 5 h0 h1 h2

theorem seed14036 (r : Model) : Yes (asgn r) (seeds 14036) :=
  moveClause r 14036 (sparseMask 0x15321f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4587 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed14037 (r : Model) : Yes (asgn r) (seeds 14037) :=
  moveClause r 14037 (sparseMask 0x13221f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4587 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed14038 (r : Model) : Yes (asgn r) (seeds 14038) :=
  moveClause r 14038 (sparseMask 0x13621f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4588 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed14039 (r : Model) : Yes (asgn r) (seeds 14039) :=
  moveClause r 14039 (sparseMask 0x17e21f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4588 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
