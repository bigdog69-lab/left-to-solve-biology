import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3600 (r : Model) : Yes (asgn r) (seeds 3600) :=
  moveClause r 3600 (sparseMask 0x8c0925) (by decide +kernel) fun h =>
  let h0 := neg h (eq1172 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed3601 (r : Model) : Yes (asgn r) (seeds 3601) :=
  moveClause r 3601 (sparseMask 0x8fe0925) (by decide +kernel) fun h =>
  let h0 := neg h (eq1172 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.2

theorem seed3602 (r : Model) : Yes (asgn r) (seeds 3602) :=
  moveClause r 3602 (sparseMask 0x8b08fd0926) (by decide +kernel) fun h =>
  let h0 := pos h (eq1172 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1152 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3603 (r : Model) : Yes (asgn r) (seeds 3603) :=
  moveClause r 3603 (sparseMask 0x900927) (by decide +kernel) fun h =>
  let h0 := neg h (eq1173 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed3604 (r : Model) : Yes (asgn r) (seeds 3604) :=
  moveClause r 3604 (sparseMask 0x9020927) (by decide +kernel) fun h =>
  let h0 := neg h (eq1173 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3605 (r : Model) : Yes (asgn r) (seeds 3605) :=
  moveClause r 3605 (sparseMask 0x8f09010928) (by decide +kernel) fun h =>
  let h0 := pos h (eq1173 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3606 (r : Model) : Yes (asgn r) (seeds 3606) :=
  moveClause r 3606 (sparseMask 0x940929) (by decide +kernel) fun h =>
  let h0 := neg h (eq1174 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed3607 (r : Model) : Yes (asgn r) (seeds 3607) :=
  moveClause r 3607 (sparseMask 0x9060929) (by decide +kernel) fun h =>
  let h0 := neg h (eq1174 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3608 (r : Model) : Yes (asgn r) (seeds 3608) :=
  moveClause r 3608 (sparseMask 0x930905092a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1174 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3609 (r : Model) : Yes (asgn r) (seeds 3609) :=
  moveClause r 3609 (sparseMask 0x98092b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1175 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed3610 (r : Model) : Yes (asgn r) (seeds 3610) :=
  moveClause r 3610 (sparseMask 0x90a092b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1175 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3611 (r : Model) : Yes (asgn r) (seeds 3611) :=
  moveClause r 3611 (sparseMask 0x970909092c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1175 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3612 (r : Model) : Yes (asgn r) (seeds 3612) :=
  moveClause r 3612 (sparseMask 0xa0092d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1176 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed3613 (r : Model) : Yes (asgn r) (seeds 3613) :=
  moveClause r 3613 (sparseMask 0x910092d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1176 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3614 (r : Model) : Yes (asgn r) (seeds 3614) :=
  moveClause r 3614 (sparseMask 0x9f090f092e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1176 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3615 (r : Model) : Yes (asgn r) (seeds 3615) :=
  moveClause r 3615 (sparseMask 0x92d092f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1177 r) rfl
  let h1 := neg h (eq1176 r) rfl
  h0.1 h1

theorem seed3616 (r : Model) : Yes (asgn r) (seeds 3616) :=
  moveClause r 3616 (sparseMask 0x92b092f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1177 r) rfl
  let h1 := neg h (eq1175 r) rfl
  h0.2.1 h1

theorem seed3617 (r : Model) : Yes (asgn r) (seeds 3617) :=
  moveClause r 3617 (sparseMask 0x929092f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1177 r) rfl
  let h1 := neg h (eq1174 r) rfl
  h0.2.2.1 h1

theorem seed3618 (r : Model) : Yes (asgn r) (seeds 3618) :=
  moveClause r 3618 (sparseMask 0x927092f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1177 r) rfl
  let h1 := neg h (eq1173 r) rfl
  h0.2.2.2.1 h1

theorem seed3619 (r : Model) : Yes (asgn r) (seeds 3619) :=
  moveClause r 3619 (sparseMask 0x925092f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1177 r) rfl
  let h1 := neg h (eq1172 r) rfl
  h0.2.2.2.2 h1

theorem seed3620 (r : Model) : Yes (asgn r) (seeds 3620) :=
  moveClause r 3620 (sparseMask 0x9260928092a092c092e0930) (by decide +kernel) fun h =>
  let h0 := pos h (eq1177 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1174 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3621 (r : Model) : Yes (asgn r) (seeds 3621) :=
  moveClause r 3621 (sparseMask 0x3d30930) (by decide +kernel) fun h =>
  let h0 := neg h (eq491 r) rfl
  let h1 := pos h (eq1177 r) rfl
  h1 ⟨(fun x : q1176 r => r.q.back 9 2 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1175 r => r.q.back 9 2 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1174 r => r.q.back 9 2 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1173 r => r.q.back 9 2 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1172 r => r.q.back 9 2 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3622 (r : Model) : Yes (asgn r) (seeds 3622) :=
  moveClause r 3622 (sparseMask 0xbc04db) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 (swap r 9 3 (r.q.sub 9 3 h0))

theorem seed3623 (r : Model) : Yes (asgn r) (seeds 3623) :=
  moveClause r 3623 (sparseMask 0x41704db) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq525 r) rfl
  r.q.asymm 9 3 h0 h1

theorem seed3624 (r : Model) : Yes (asgn r) (seeds 3624) :=
  moveClause r 3624 (sparseMask 0xbb00d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq95 r) rfl
  r.q.gap 9 3 h0 (swap r 3 9 h1)

theorem seed3625 (r : Model) : Yes (asgn r) (seeds 3625) :=
  moveClause r 3625 (sparseMask 0xc00931) (by decide +kernel) fun h =>
  let h0 := neg h (eq1178 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed3626 (r : Model) : Yes (asgn r) (seeds 3626) :=
  moveClause r 3626 (sparseMask 0x1be0931) (by decide +kernel) fun h =>
  let h0 := neg h (eq1178 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3627 (r : Model) : Yes (asgn r) (seeds 3627) :=
  moveClause r 3627 (sparseMask 0xbf01bd0932) (by decide +kernel) fun h =>
  let h0 := pos h (eq1178 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3628 (r : Model) : Yes (asgn r) (seeds 3628) :=
  moveClause r 3628 (sparseMask 0x4db0931) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := neg h (eq1178 r) rfl
  (fun x : q1178 r => r.q.forward 9 3 10 h0 x.2 (swap r 3 10 x.1)) h1

theorem seed3629 (r : Model) : Yes (asgn r) (seeds 3629) :=
  moveClause r 3629 (sparseMask 0xc60933) (by decide +kernel) fun h =>
  let h0 := neg h (eq1179 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed3630 (r : Model) : Yes (asgn r) (seeds 3630) :=
  moveClause r 3630 (sparseMask 0x8fe0933) (by decide +kernel) fun h =>
  let h0 := neg h (eq1179 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.2

theorem seed3631 (r : Model) : Yes (asgn r) (seeds 3631) :=
  moveClause r 3631 (sparseMask 0xc508fd0934) (by decide +kernel) fun h =>
  let h0 := pos h (eq1179 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1152 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3632 (r : Model) : Yes (asgn r) (seeds 3632) :=
  moveClause r 3632 (sparseMask 0xca0935) (by decide +kernel) fun h =>
  let h0 := neg h (eq1180 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed3633 (r : Model) : Yes (asgn r) (seeds 3633) :=
  moveClause r 3633 (sparseMask 0x9020935) (by decide +kernel) fun h =>
  let h0 := neg h (eq1180 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3634 (r : Model) : Yes (asgn r) (seeds 3634) :=
  moveClause r 3634 (sparseMask 0xc909010936) (by decide +kernel) fun h =>
  let h0 := pos h (eq1180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3635 (r : Model) : Yes (asgn r) (seeds 3635) :=
  moveClause r 3635 (sparseMask 0xce0937) (by decide +kernel) fun h =>
  let h0 := neg h (eq1181 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed3636 (r : Model) : Yes (asgn r) (seeds 3636) :=
  moveClause r 3636 (sparseMask 0x9060937) (by decide +kernel) fun h =>
  let h0 := neg h (eq1181 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3637 (r : Model) : Yes (asgn r) (seeds 3637) :=
  moveClause r 3637 (sparseMask 0xcd09050938) (by decide +kernel) fun h =>
  let h0 := pos h (eq1181 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3638 (r : Model) : Yes (asgn r) (seeds 3638) :=
  moveClause r 3638 (sparseMask 0xd20939) (by decide +kernel) fun h =>
  let h0 := neg h (eq1182 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed3639 (r : Model) : Yes (asgn r) (seeds 3639) :=
  moveClause r 3639 (sparseMask 0x90a0939) (by decide +kernel) fun h =>
  let h0 := neg h (eq1182 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3640 (r : Model) : Yes (asgn r) (seeds 3640) :=
  moveClause r 3640 (sparseMask 0xd10909093a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1182 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3641 (r : Model) : Yes (asgn r) (seeds 3641) :=
  moveClause r 3641 (sparseMask 0xda093b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1183 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed3642 (r : Model) : Yes (asgn r) (seeds 3642) :=
  moveClause r 3642 (sparseMask 0x910093b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1183 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3643 (r : Model) : Yes (asgn r) (seeds 3643) :=
  moveClause r 3643 (sparseMask 0xd9090f093c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1183 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3644 (r : Model) : Yes (asgn r) (seeds 3644) :=
  moveClause r 3644 (sparseMask 0x93b093d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1184 r) rfl
  let h1 := neg h (eq1183 r) rfl
  h0.1 h1

theorem seed3645 (r : Model) : Yes (asgn r) (seeds 3645) :=
  moveClause r 3645 (sparseMask 0x939093d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1184 r) rfl
  let h1 := neg h (eq1182 r) rfl
  h0.2.1 h1

theorem seed3646 (r : Model) : Yes (asgn r) (seeds 3646) :=
  moveClause r 3646 (sparseMask 0x937093d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1184 r) rfl
  let h1 := neg h (eq1181 r) rfl
  h0.2.2.1 h1

theorem seed3647 (r : Model) : Yes (asgn r) (seeds 3647) :=
  moveClause r 3647 (sparseMask 0x935093d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1184 r) rfl
  let h1 := neg h (eq1180 r) rfl
  h0.2.2.2.1 h1

theorem seed3648 (r : Model) : Yes (asgn r) (seeds 3648) :=
  moveClause r 3648 (sparseMask 0x933093d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1184 r) rfl
  let h1 := neg h (eq1179 r) rfl
  h0.2.2.2.2 h1

theorem seed3649 (r : Model) : Yes (asgn r) (seeds 3649) :=
  moveClause r 3649 (sparseMask 0x93409360938093a093c093e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1184 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1181 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3650 (r : Model) : Yes (asgn r) (seeds 3650) :=
  moveClause r 3650 (sparseMask 0x4db093e) (by decide +kernel) fun h =>
  let h0 := neg h (eq623 r) rfl
  let h1 := pos h (eq1184 r) rfl
  h1 ⟨(fun x : q1183 r => r.q.back 9 3 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1182 r => r.q.back 9 3 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1181 r => r.q.back 9 3 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1180 r => r.q.back 9 3 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1179 r => r.q.back 9 3 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3651 (r : Model) : Yes (asgn r) (seeds 3651) :=
  moveClause r 3651 (sparseMask 0xf605dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 (swap r 9 4 (r.q.sub 9 4 h0))

theorem seed3652 (r : Model) : Yes (asgn r) (seeds 3652) :=
  moveClause r 3652 (sparseMask 0x51f05dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq657 r) rfl
  r.q.asymm 9 4 h0 h1

theorem seed3653 (r : Model) : Yes (asgn r) (seeds 3653) :=
  moveClause r 3653 (sparseMask 0xf5010f) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq124 r) rfl
  r.q.gap 9 4 h0 (swap r 4 9 h1)

theorem seed3654 (r : Model) : Yes (asgn r) (seeds 3654) :=
  moveClause r 3654 (sparseMask 0xfa093f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1185 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.1

theorem seed3655 (r : Model) : Yes (asgn r) (seeds 3655) :=
  moveClause r 3655 (sparseMask 0x1be093f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1185 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3656 (r : Model) : Yes (asgn r) (seeds 3656) :=
  moveClause r 3656 (sparseMask 0xf901bd0940) (by decide +kernel) fun h =>
  let h0 := pos h (eq1185 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3657 (r : Model) : Yes (asgn r) (seeds 3657) :=
  moveClause r 3657 (sparseMask 0x5dd093f) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := neg h (eq1185 r) rfl
  (fun x : q1185 r => r.q.forward 9 4 10 h0 x.2 (swap r 4 10 x.1)) h1

theorem seed3658 (r : Model) : Yes (asgn r) (seeds 3658) :=
  moveClause r 3658 (sparseMask 0x1000941) (by decide +kernel) fun h =>
  let h0 := neg h (eq1186 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed3659 (r : Model) : Yes (asgn r) (seeds 3659) :=
  moveClause r 3659 (sparseMask 0x8fe0941) (by decide +kernel) fun h =>
  let h0 := neg h (eq1186 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.2

theorem seed3660 (r : Model) : Yes (asgn r) (seeds 3660) :=
  moveClause r 3660 (sparseMask 0xff08fd0942) (by decide +kernel) fun h =>
  let h0 := pos h (eq1186 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1152 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3661 (r : Model) : Yes (asgn r) (seeds 3661) :=
  moveClause r 3661 (sparseMask 0x1040943) (by decide +kernel) fun h =>
  let h0 := neg h (eq1187 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed3662 (r : Model) : Yes (asgn r) (seeds 3662) :=
  moveClause r 3662 (sparseMask 0x9020943) (by decide +kernel) fun h =>
  let h0 := neg h (eq1187 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3663 (r : Model) : Yes (asgn r) (seeds 3663) :=
  moveClause r 3663 (sparseMask 0x10309010944) (by decide +kernel) fun h =>
  let h0 := pos h (eq1187 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3664 (r : Model) : Yes (asgn r) (seeds 3664) :=
  moveClause r 3664 (sparseMask 0x1080945) (by decide +kernel) fun h =>
  let h0 := neg h (eq1188 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed3665 (r : Model) : Yes (asgn r) (seeds 3665) :=
  moveClause r 3665 (sparseMask 0x9060945) (by decide +kernel) fun h =>
  let h0 := neg h (eq1188 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3666 (r : Model) : Yes (asgn r) (seeds 3666) :=
  moveClause r 3666 (sparseMask 0x10709050946) (by decide +kernel) fun h =>
  let h0 := pos h (eq1188 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3667 (r : Model) : Yes (asgn r) (seeds 3667) :=
  moveClause r 3667 (sparseMask 0x10c0947) (by decide +kernel) fun h =>
  let h0 := neg h (eq1189 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed3668 (r : Model) : Yes (asgn r) (seeds 3668) :=
  moveClause r 3668 (sparseMask 0x90a0947) (by decide +kernel) fun h =>
  let h0 := neg h (eq1189 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3669 (r : Model) : Yes (asgn r) (seeds 3669) :=
  moveClause r 3669 (sparseMask 0x10b09090948) (by decide +kernel) fun h =>
  let h0 := pos h (eq1189 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3670 (r : Model) : Yes (asgn r) (seeds 3670) :=
  moveClause r 3670 (sparseMask 0x1140949) (by decide +kernel) fun h =>
  let h0 := neg h (eq1190 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed3671 (r : Model) : Yes (asgn r) (seeds 3671) :=
  moveClause r 3671 (sparseMask 0x9100949) (by decide +kernel) fun h =>
  let h0 := neg h (eq1190 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3672 (r : Model) : Yes (asgn r) (seeds 3672) :=
  moveClause r 3672 (sparseMask 0x113090f094a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1190 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3673 (r : Model) : Yes (asgn r) (seeds 3673) :=
  moveClause r 3673 (sparseMask 0x949094b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1191 r) rfl
  let h1 := neg h (eq1190 r) rfl
  h0.1 h1

theorem seed3674 (r : Model) : Yes (asgn r) (seeds 3674) :=
  moveClause r 3674 (sparseMask 0x947094b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1191 r) rfl
  let h1 := neg h (eq1189 r) rfl
  h0.2.1 h1

theorem seed3675 (r : Model) : Yes (asgn r) (seeds 3675) :=
  moveClause r 3675 (sparseMask 0x945094b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1191 r) rfl
  let h1 := neg h (eq1188 r) rfl
  h0.2.2.1 h1

theorem seed3676 (r : Model) : Yes (asgn r) (seeds 3676) :=
  moveClause r 3676 (sparseMask 0x943094b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1191 r) rfl
  let h1 := neg h (eq1187 r) rfl
  h0.2.2.2.1 h1

theorem seed3677 (r : Model) : Yes (asgn r) (seeds 3677) :=
  moveClause r 3677 (sparseMask 0x941094b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1191 r) rfl
  let h1 := neg h (eq1186 r) rfl
  h0.2.2.2.2 h1

theorem seed3678 (r : Model) : Yes (asgn r) (seeds 3678) :=
  moveClause r 3678 (sparseMask 0x942094409460948094a094c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1191 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1188 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3679 (r : Model) : Yes (asgn r) (seeds 3679) :=
  moveClause r 3679 (sparseMask 0x5dd094c) (by decide +kernel) fun h =>
  let h0 := neg h (eq752 r) rfl
  let h1 := pos h (eq1191 r) rfl
  h1 ⟨(fun x : q1190 r => r.q.back 9 4 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1189 r => r.q.back 9 4 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1188 r => r.q.back 9 4 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1187 r => r.q.back 9 4 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1186 r => r.q.back 9 4 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3680 (r : Model) : Yes (asgn r) (seeds 3680) :=
  moveClause r 3680 (sparseMask 0x12806c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 (swap r 9 5 (r.q.sub 9 5 h0))

theorem seed3681 (r : Model) : Yes (asgn r) (seeds 3681) :=
  moveClause r 3681 (sparseMask 0x127013d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq149 r) rfl
  r.q.gap 9 5 h0 (swap r 5 9 h1)

theorem seed3682 (r : Model) : Yes (asgn r) (seeds 3682) :=
  moveClause r 3682 (sparseMask 0x12c094d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1192 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.1

theorem seed3683 (r : Model) : Yes (asgn r) (seeds 3683) :=
  moveClause r 3683 (sparseMask 0x1be094d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1192 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3684 (r : Model) : Yes (asgn r) (seeds 3684) :=
  moveClause r 3684 (sparseMask 0x12b01bd094e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1192 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3685 (r : Model) : Yes (asgn r) (seeds 3685) :=
  moveClause r 3685 (sparseMask 0x6c3094d) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := neg h (eq1192 r) rfl
  (fun x : q1192 r => r.q.forward 9 5 10 h0 x.2 (swap r 5 10 x.1)) h1

theorem seed3686 (r : Model) : Yes (asgn r) (seeds 3686) :=
  moveClause r 3686 (sparseMask 0x132094f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1193 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed3687 (r : Model) : Yes (asgn r) (seeds 3687) :=
  moveClause r 3687 (sparseMask 0x902094f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1193 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.2

theorem seed3688 (r : Model) : Yes (asgn r) (seeds 3688) :=
  moveClause r 3688 (sparseMask 0x13109010950) (by decide +kernel) fun h =>
  let h0 := pos h (eq1193 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq1154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3689 (r : Model) : Yes (asgn r) (seeds 3689) :=
  moveClause r 3689 (sparseMask 0x1360951) (by decide +kernel) fun h =>
  let h0 := neg h (eq1194 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed3690 (r : Model) : Yes (asgn r) (seeds 3690) :=
  moveClause r 3690 (sparseMask 0x9060951) (by decide +kernel) fun h =>
  let h0 := neg h (eq1194 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3691 (r : Model) : Yes (asgn r) (seeds 3691) :=
  moveClause r 3691 (sparseMask 0x13509050952) (by decide +kernel) fun h =>
  let h0 := pos h (eq1194 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3692 (r : Model) : Yes (asgn r) (seeds 3692) :=
  moveClause r 3692 (sparseMask 0x13a0953) (by decide +kernel) fun h =>
  let h0 := neg h (eq1195 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed3693 (r : Model) : Yes (asgn r) (seeds 3693) :=
  moveClause r 3693 (sparseMask 0x90a0953) (by decide +kernel) fun h =>
  let h0 := neg h (eq1195 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3694 (r : Model) : Yes (asgn r) (seeds 3694) :=
  moveClause r 3694 (sparseMask 0x13909090954) (by decide +kernel) fun h =>
  let h0 := pos h (eq1195 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3695 (r : Model) : Yes (asgn r) (seeds 3695) :=
  moveClause r 3695 (sparseMask 0x1420955) (by decide +kernel) fun h =>
  let h0 := neg h (eq1196 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed3696 (r : Model) : Yes (asgn r) (seeds 3696) :=
  moveClause r 3696 (sparseMask 0x9100955) (by decide +kernel) fun h =>
  let h0 := neg h (eq1196 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3697 (r : Model) : Yes (asgn r) (seeds 3697) :=
  moveClause r 3697 (sparseMask 0x141090f0956) (by decide +kernel) fun h =>
  let h0 := pos h (eq1196 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3698 (r : Model) : Yes (asgn r) (seeds 3698) :=
  moveClause r 3698 (sparseMask 0x9550957) (by decide +kernel) fun h =>
  let h0 := neg h (eq1197 r) rfl
  let h1 := neg h (eq1196 r) rfl
  h0.1 h1

theorem seed3699 (r : Model) : Yes (asgn r) (seeds 3699) :=
  moveClause r 3699 (sparseMask 0x9530957) (by decide +kernel) fun h =>
  let h0 := neg h (eq1197 r) rfl
  let h1 := neg h (eq1195 r) rfl
  h0.2.1 h1

theorem seed3700 (r : Model) : Yes (asgn r) (seeds 3700) :=
  moveClause r 3700 (sparseMask 0x9510957) (by decide +kernel) fun h =>
  let h0 := neg h (eq1197 r) rfl
  let h1 := neg h (eq1194 r) rfl
  h0.2.2.1 h1

theorem seed3701 (r : Model) : Yes (asgn r) (seeds 3701) :=
  moveClause r 3701 (sparseMask 0x94f0957) (by decide +kernel) fun h =>
  let h0 := neg h (eq1197 r) rfl
  let h1 := neg h (eq1193 r) rfl
  h0.2.2.2 h1

theorem seed3702 (r : Model) : Yes (asgn r) (seeds 3702) :=
  moveClause r 3702 (sparseMask 0x9500952095409560958) (by decide +kernel) fun h =>
  let h0 := pos h (eq1197 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1195 r) rfl
  let h3 := pos h (eq1194 r) rfl
  let h4 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed3703 (r : Model) : Yes (asgn r) (seeds 3703) :=
  moveClause r 3703 (sparseMask 0x6c30958) (by decide +kernel) fun h =>
  let h0 := neg h (eq867 r) rfl
  let h1 := pos h (eq1197 r) rfl
  h1 ⟨(fun x : q1196 r => r.q.back 9 5 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1195 r => r.q.back 9 5 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1194 r => r.q.back 9 5 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1193 r => r.q.back 9 5 6 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3704 (r : Model) : Yes (asgn r) (seeds 3704) :=
  moveClause r 3704 (sparseMask 0x1540793) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 (swap r 9 6 (r.q.sub 9 6 h0))

theorem seed3705 (r : Model) : Yes (asgn r) (seeds 3705) :=
  moveClause r 3705 (sparseMask 0x6f70793) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq893 r) rfl
  r.q.asymm 9 6 h0 h1

theorem seed3706 (r : Model) : Yes (asgn r) (seeds 3706) :=
  moveClause r 3706 (sparseMask 0x1530165) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq171 r) rfl
  r.q.gap 9 6 h0 (swap r 6 9 h1)

theorem seed3707 (r : Model) : Yes (asgn r) (seeds 3707) :=
  moveClause r 3707 (sparseMask 0x1580959) (by decide +kernel) fun h =>
  let h0 := neg h (eq1198 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.1

theorem seed3708 (r : Model) : Yes (asgn r) (seeds 3708) :=
  moveClause r 3708 (sparseMask 0x1be0959) (by decide +kernel) fun h =>
  let h0 := neg h (eq1198 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3709 (r : Model) : Yes (asgn r) (seeds 3709) :=
  moveClause r 3709 (sparseMask 0x15701bd095a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1198 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3710 (r : Model) : Yes (asgn r) (seeds 3710) :=
  moveClause r 3710 (sparseMask 0x7930959) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := neg h (eq1198 r) rfl
  (fun x : q1198 r => r.q.forward 9 6 10 h0 x.2 (swap r 6 10 x.1)) h1

theorem seed3711 (r : Model) : Yes (asgn r) (seeds 3711) :=
  moveClause r 3711 (sparseMask 0x15e095b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1199 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed3712 (r : Model) : Yes (asgn r) (seeds 3712) :=
  moveClause r 3712 (sparseMask 0x906095b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1199 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.2

theorem seed3713 (r : Model) : Yes (asgn r) (seeds 3713) :=
  moveClause r 3713 (sparseMask 0x15d0905095c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1199 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq1156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3714 (r : Model) : Yes (asgn r) (seeds 3714) :=
  moveClause r 3714 (sparseMask 0x162095d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1200 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed3715 (r : Model) : Yes (asgn r) (seeds 3715) :=
  moveClause r 3715 (sparseMask 0x90a095d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1200 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3716 (r : Model) : Yes (asgn r) (seeds 3716) :=
  moveClause r 3716 (sparseMask 0x1610909095e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1200 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3717 (r : Model) : Yes (asgn r) (seeds 3717) :=
  moveClause r 3717 (sparseMask 0x16a095f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1201 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed3718 (r : Model) : Yes (asgn r) (seeds 3718) :=
  moveClause r 3718 (sparseMask 0x910095f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1201 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3719 (r : Model) : Yes (asgn r) (seeds 3719) :=
  moveClause r 3719 (sparseMask 0x169090f0960) (by decide +kernel) fun h =>
  let h0 := pos h (eq1201 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3720 (r : Model) : Yes (asgn r) (seeds 3720) :=
  moveClause r 3720 (sparseMask 0x95f0961) (by decide +kernel) fun h =>
  let h0 := neg h (eq1202 r) rfl
  let h1 := neg h (eq1201 r) rfl
  h0.1 h1

theorem seed3721 (r : Model) : Yes (asgn r) (seeds 3721) :=
  moveClause r 3721 (sparseMask 0x95d0961) (by decide +kernel) fun h =>
  let h0 := neg h (eq1202 r) rfl
  let h1 := neg h (eq1200 r) rfl
  h0.2.1 h1

theorem seed3722 (r : Model) : Yes (asgn r) (seeds 3722) :=
  moveClause r 3722 (sparseMask 0x95b0961) (by decide +kernel) fun h =>
  let h0 := neg h (eq1202 r) rfl
  let h1 := neg h (eq1199 r) rfl
  h0.2.2 h1

theorem seed3723 (r : Model) : Yes (asgn r) (seeds 3723) :=
  moveClause r 3723 (sparseMask 0x95c095e09600962) (by decide +kernel) fun h =>
  let h0 := pos h (eq1202 r) rfl
  let h1 := pos h (eq1201 r) rfl
  let h2 := pos h (eq1200 r) rfl
  let h3 := pos h (eq1199 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3724 (r : Model) : Yes (asgn r) (seeds 3724) :=
  moveClause r 3724 (sparseMask 0x7930962) (by decide +kernel) fun h =>
  let h0 := neg h (eq971 r) rfl
  let h1 := pos h (eq1202 r) rfl
  h1 ⟨(fun x : q1201 r => r.q.back 9 6 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1200 r => r.q.back 9 6 8 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1199 r => r.q.back 9 6 7 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3725 (r : Model) : Yes (asgn r) (seeds 3725) :=
  moveClause r 3725 (sparseMask 0x17a084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 (swap r 9 7 (r.q.sub 9 7 h0))

theorem seed3726 (r : Model) : Yes (asgn r) (seeds 3726) :=
  moveClause r 3726 (sparseMask 0x1790187) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq190 r) rfl
  r.q.gap 9 7 h0 (swap r 7 9 h1)

theorem seed3727 (r : Model) : Yes (asgn r) (seeds 3727) :=
  moveClause r 3727 (sparseMask 0x17e0963) (by decide +kernel) fun h =>
  let h0 := neg h (eq1203 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.1

theorem seed3728 (r : Model) : Yes (asgn r) (seeds 3728) :=
  moveClause r 3728 (sparseMask 0x1be0963) (by decide +kernel) fun h =>
  let h0 := neg h (eq1203 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3729 (r : Model) : Yes (asgn r) (seeds 3729) :=
  moveClause r 3729 (sparseMask 0x17d01bd0964) (by decide +kernel) fun h =>
  let h0 := pos h (eq1203 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3730 (r : Model) : Yes (asgn r) (seeds 3730) :=
  moveClause r 3730 (sparseMask 0x84d0963) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := neg h (eq1203 r) rfl
  (fun x : q1203 r => r.q.forward 9 7 10 h0 x.2 (swap r 7 10 x.1)) h1

theorem seed3731 (r : Model) : Yes (asgn r) (seeds 3731) :=
  moveClause r 3731 (sparseMask 0x1840965) (by decide +kernel) fun h =>
  let h0 := neg h (eq1204 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed3732 (r : Model) : Yes (asgn r) (seeds 3732) :=
  moveClause r 3732 (sparseMask 0x90a0965) (by decide +kernel) fun h =>
  let h0 := neg h (eq1204 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.2

theorem seed3733 (r : Model) : Yes (asgn r) (seeds 3733) :=
  moveClause r 3733 (sparseMask 0x18309090966) (by decide +kernel) fun h =>
  let h0 := pos h (eq1204 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq1158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3734 (r : Model) : Yes (asgn r) (seeds 3734) :=
  moveClause r 3734 (sparseMask 0x18c0967) (by decide +kernel) fun h =>
  let h0 := neg h (eq1205 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed3735 (r : Model) : Yes (asgn r) (seeds 3735) :=
  moveClause r 3735 (sparseMask 0x9100967) (by decide +kernel) fun h =>
  let h0 := neg h (eq1205 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3736 (r : Model) : Yes (asgn r) (seeds 3736) :=
  moveClause r 3736 (sparseMask 0x18b090f0968) (by decide +kernel) fun h =>
  let h0 := pos h (eq1205 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3737 (r : Model) : Yes (asgn r) (seeds 3737) :=
  moveClause r 3737 (sparseMask 0x9670969) (by decide +kernel) fun h =>
  let h0 := neg h (eq1206 r) rfl
  let h1 := neg h (eq1205 r) rfl
  h0.1 h1

theorem seed3738 (r : Model) : Yes (asgn r) (seeds 3738) :=
  moveClause r 3738 (sparseMask 0x9650969) (by decide +kernel) fun h =>
  let h0 := neg h (eq1206 r) rfl
  let h1 := neg h (eq1204 r) rfl
  h0.2 h1

theorem seed3739 (r : Model) : Yes (asgn r) (seeds 3739) :=
  moveClause r 3739 (sparseMask 0x9660968096a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1206 r) rfl
  let h1 := pos h (eq1205 r) rfl
  let h2 := pos h (eq1204 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3740 (r : Model) : Yes (asgn r) (seeds 3740) :=
  moveClause r 3740 (sparseMask 0x84d096a) (by decide +kernel) fun h =>
  let h0 := neg h (eq1064 r) rfl
  let h1 := pos h (eq1206 r) rfl
  h1 ⟨(fun x : q1205 r => r.q.back 9 7 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩),(fun x : q1204 r => r.q.back 9 7 8 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3741 (r : Model) : Yes (asgn r) (seeds 3741) :=
  moveClause r 3741 (sparseMask 0x19a08f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 (swap r 9 8 (r.q.sub 9 8 h0))

theorem seed3742 (r : Model) : Yes (asgn r) (seeds 3742) :=
  moveClause r 3742 (sparseMask 0x19901a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq206 r) rfl
  r.q.gap 9 8 h0 (swap r 8 9 h1)

theorem seed3743 (r : Model) : Yes (asgn r) (seeds 3743) :=
  moveClause r 3743 (sparseMask 0x19e096b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1207 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.1

theorem seed3744 (r : Model) : Yes (asgn r) (seeds 3744) :=
  moveClause r 3744 (sparseMask 0x1be096b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1207 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2

theorem seed3745 (r : Model) : Yes (asgn r) (seeds 3745) :=
  moveClause r 3745 (sparseMask 0x19d01bd096c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1207 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := neg h (eq224 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3746 (r : Model) : Yes (asgn r) (seeds 3746) :=
  moveClause r 3746 (sparseMask 0x8f1096b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq1207 r) rfl
  (fun x : q1207 r => r.q.forward 9 8 10 h0 x.2 (swap r 8 10 x.1)) h1

theorem seed3747 (r : Model) : Yes (asgn r) (seeds 3747) :=
  moveClause r 3747 (sparseMask 0x1a8096d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1208 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed3748 (r : Model) : Yes (asgn r) (seeds 3748) :=
  moveClause r 3748 (sparseMask 0x910096d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1208 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.2

theorem seed3749 (r : Model) : Yes (asgn r) (seeds 3749) :=
  moveClause r 3749 (sparseMask 0x1a7090f096e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1208 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq1161 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3750 (r : Model) : Yes (asgn r) (seeds 3750) :=
  moveClause r 3750 (sparseMask 0x8f1096d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1146 r) rfl
  let h1 := neg h (eq1208 r) rfl
  (fun x : q1208 r => r.q.back 9 8 10 h0 x.1 ⟨(swap r 9 10 x.2.2),x.2.1⟩) h1

theorem seed3751 (r : Model) : Yes (asgn r) (seeds 3751) :=
  moveClause r 3751 (sparseMask 0x1b8090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 ((r.q.sub 9 10 h0))

theorem seed3752 (r : Model) : Yes (asgn r) (seeds 3752) :=
  moveClause r 3752 (sparseMask 0x90d096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1160 r) rfl
  let h1 := neg h (eq1209 r) rfl
  r.q.asymm 9 10 h0 h1

theorem seed3753 (r : Model) : Yes (asgn r) (seeds 3753) :=
  moveClause r 3753 (sparseMask 0x6201c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 (swap r 10 0 (r.q.sub 10 0 h0))

theorem seed3754 (r : Model) : Yes (asgn r) (seeds 3754) :=
  moveClause r 3754 (sparseMask 0x6301c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq226 r) rfl
  let h1 := neg h (eq51 r) rfl
  r.q.asymm 10 0 h0 h1

theorem seed3755 (r : Model) : Yes (asgn r) (seeds 3755) :=
  moveClause r 3755 0x1000000000000001000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq50 r) rfl
  r.q.gap 10 0 h0 (swap r 0 10 h1)

theorem seed3756 (r : Model) : Yes (asgn r) (seeds 3756) :=
  moveClause r 3756 (sparseMask 0x6d10971) (by decide +kernel) fun h =>
  let h0 := neg h (eq1210 r) rfl
  let h1 := neg h (eq874 r) rfl
  h0.1 h1

theorem seed3757 (r : Model) : Yes (asgn r) (seeds 3757) :=
  moveClause r 3757 (sparseMask 0x12c0971) (by decide +kernel) fun h =>
  let h0 := neg h (eq1210 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed3758 (r : Model) : Yes (asgn r) (seeds 3758) :=
  moveClause r 3758 (sparseMask 0x12b06d20972) (by decide +kernel) fun h =>
  let h0 := pos h (eq1210 r) rfl
  let h1 := pos h (eq874 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3759 (r : Model) : Yes (asgn r) (seeds 3759) :=
  moveClause r 3759 (sparseMask 0x80973) (by decide +kernel) fun h =>
  let h0 := neg h (eq1211 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed3760 (r : Model) : Yes (asgn r) (seeds 3760) :=
  moveClause r 3760 (sparseMask 0x79f0975) (by decide +kernel) fun h =>
  let h0 := neg h (eq1212 r) rfl
  let h1 := neg h (eq977 r) rfl
  h0.1 h1

theorem seed3761 (r : Model) : Yes (asgn r) (seeds 3761) :=
  moveClause r 3761 (sparseMask 0x1580975) (by decide +kernel) fun h =>
  let h0 := neg h (eq1212 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed3762 (r : Model) : Yes (asgn r) (seeds 3762) :=
  moveClause r 3762 (sparseMask 0x15707a00976) (by decide +kernel) fun h =>
  let h0 := pos h (eq1212 r) rfl
  let h1 := pos h (eq977 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3763 (r : Model) : Yes (asgn r) (seeds 3763) :=
  moveClause r 3763 (sparseMask 0xe0977) (by decide +kernel) fun h =>
  let h0 := neg h (eq1213 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed3764 (r : Model) : Yes (asgn r) (seeds 3764) :=
  moveClause r 3764 (sparseMask 0x9760977) (by decide +kernel) fun h =>
  let h0 := neg h (eq1213 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.2

theorem seed3765 (r : Model) : Yes (asgn r) (seeds 3765) :=
  moveClause r 3765 (sparseMask 0x8570979) (by decide +kernel) fun h =>
  let h0 := neg h (eq1214 r) rfl
  let h1 := neg h (eq1069 r) rfl
  h0.1 h1

theorem seed3766 (r : Model) : Yes (asgn r) (seeds 3766) :=
  moveClause r 3766 (sparseMask 0x17e0979) (by decide +kernel) fun h =>
  let h0 := neg h (eq1214 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed3767 (r : Model) : Yes (asgn r) (seeds 3767) :=
  moveClause r 3767 (sparseMask 0x17d0858097a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1214 r) rfl
  let h1 := pos h (eq1069 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3768 (r : Model) : Yes (asgn r) (seeds 3768) :=
  moveClause r 3768 (sparseMask 0x14097b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1215 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed3769 (r : Model) : Yes (asgn r) (seeds 3769) :=
  moveClause r 3769 (sparseMask 0x97a097b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1215 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.2

theorem seed3770 (r : Model) : Yes (asgn r) (seeds 3770) :=
  moveClause r 3770 (sparseMask 0x8f7097d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1216 r) rfl
  let h1 := neg h (eq1149 r) rfl
  h0.1 h1

theorem seed3771 (r : Model) : Yes (asgn r) (seeds 3771) :=
  moveClause r 3771 (sparseMask 0x19e097d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1216 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed3772 (r : Model) : Yes (asgn r) (seeds 3772) :=
  moveClause r 3772 (sparseMask 0x19d08f8097e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1216 r) rfl
  let h1 := pos h (eq1149 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3773 (r : Model) : Yes (asgn r) (seeds 3773) :=
  moveClause r 3773 (sparseMask 0x1a097f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1217 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed3774 (r : Model) : Yes (asgn r) (seeds 3774) :=
  moveClause r 3774 (sparseMask 0x97e097f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1217 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.2

theorem seed3775 (r : Model) : Yes (asgn r) (seeds 3775) :=
  moveClause r 3775 (sparseMask 0x19097d0980) (by decide +kernel) fun h =>
  let h0 := pos h (eq1217 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq1216 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3776 (r : Model) : Yes (asgn r) (seeds 3776) :=
  moveClause r 3776 (sparseMask 0x96f0981) (by decide +kernel) fun h =>
  let h0 := neg h (eq1218 r) rfl
  let h1 := neg h (eq1209 r) rfl
  h0.1 h1

theorem seed3777 (r : Model) : Yes (asgn r) (seeds 3777) :=
  moveClause r 3777 (sparseMask 0x1b80981) (by decide +kernel) fun h =>
  let h0 := neg h (eq1218 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3778 (r : Model) : Yes (asgn r) (seeds 3778) :=
  moveClause r 3778 (sparseMask 0x1b709700982) (by decide +kernel) fun h =>
  let h0 := pos h (eq1218 r) rfl
  let h1 := pos h (eq1209 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3779 (r : Model) : Yes (asgn r) (seeds 3779) :=
  moveClause r 3779 (sparseMask 0x200983) (by decide +kernel) fun h =>
  let h0 := neg h (eq1219 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

end ElevenFiveSAT
