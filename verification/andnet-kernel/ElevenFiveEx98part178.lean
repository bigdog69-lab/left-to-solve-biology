import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28480 (r : Model) : Yes (asgn r) (seeds 28480) :=
  moveClause r 28480 (sparseMask 0xff018b02ff0599068509bf09cd0a8b0b7531633167318b321d322132b732fd339133933557355935f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 7 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h11)
    (cut4_7_5_10s r h5)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut10_2_z_up r 4 7)
    (cut10_5_z_up r 4 2)
    (cut7_4_10_us r 5 h10)
    (cut7_10_z_us r 10 4 h17)
    (cut7_2_10_us r 7 h12)
    (cut7_5_10_us r 2 h8)
    (cut2_4_7_5s r h7)
    (cut2_10_7_us r 4 h14)
    (cut2_7_z_10s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut5_4_z_us r 2 5 h20)
    (cut5_10_z_us r 2 4 h18)
    (cut5_7_z_10s r 2 h9)
    (cut5_2_z_7s r 2 h15)

theorem seed28481 (r : Model) : Yes (asgn r) (seeds 28481) :=
  moveClause r 28481 (sparseMask 0xff018b040d0599068509bf09cd0aed0b753259325b326532a732a932b732fd33913393359f35a135f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq7164 r) rfl
  let h7 := neg h (eq7163 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6750 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 7 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h11)
    (cut4_7_5_10s r h5)
    (cut4_3_5_7s r h6)
    (cut4_5_z_us r 5 3 h19)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut10_3_z_up r 4 7)
    (cut10_5_z_up r 4 3)
    (cut7_4_10_us r 5 h10)
    (cut7_10_z_us r 10 4 h17)
    (cut7_3_10_us r 7 h12)
    (cut7_5_10_us r 3 h8)
    (cut3_4_7_5s r h7)
    (cut3_10_7_us r 4 h14)
    (cut3_7_z_10s r 7 h13)
    (cut3_5_7_us r 3 h16)
    (cut5_4_z_us r 3 5 h20)
    (cut5_10_z_us r 3 4 h18)
    (cut5_7_z_10s r 3 h9)
    (cut5_3_z_7s r 3 h15)

theorem seed28482 (r : Model) : Yes (asgn r) (seeds 28482) :=
  moveClause r 28482 (sparseMask 0x50f05b1060f06e707c709c709cd0b7532af32c332fd33513353335f339133933407340936cf36d136f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7316 r) rfl
  let h7 := neg h (eq7315 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6826 r) rfl
  let h16 := neg h (eq6797 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 4 10 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h16)
    (cut4_7_6_10s r h5)
    (cut4_5_6_7s r h7)
    (cut4_6_z_5s r 6 h17)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut10_6_z_up r 4 5)
    (cut7_4_10_us r 6 h15)
    (cut7_10_z_us r 10 4 h18)
    (cut7_5_10_us r 7 h10)
    (cut7_6_10_us r 5 h8)
    (cut5_4_7_6s r h6)
    (cut5_10_7_us r 4 h12)
    (cut5_7_z_10s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_4_z_us r 5 6 h20)
    (cut6_10_z_us r 5 4 h19)
    (cut6_7_z_10s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed28483 (r : Model) : Yes (asgn r) (seeds 28483) :=
  moveClause r 28483 (sparseMask 0x51b05c405db060f06c107c70848086508ec09cd09d00b7532b332e13357335f3391339337c337c5388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7438 r) rfl
  let h7 := neg h (eq7437 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h12)
    (cut4_7_8_10s r h5)
    (cut4_5_8_7s r h7)
    (cut4_8_z_5s r 8 h13)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut10_8_z_up r 4 5)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h14)
    (cut7_5_10_us r 7 h8)
    (cut7_8_10_up r 5 h19)
    (cut5_4_7_8s r h6)
    (cut5_10_7_us r 4 h10)
    (cut5_7_z_10s r 7 h9)
    (cut5_8_7_us r 5 h11)
    (cut8_4_z_us r 5 8 h16)
    (cut8_10_z_up r 5 4 h20)
    (cut8_7_z_10p r 5 h18)
    (cut8_5_z_us r 5 7 h15)

theorem seed28484 (r : Model) : Yes (asgn r) (seeds 28484) :=
  moveClause r 28484 (sparseMask 0x52105c205ec060f06d007c708fd096609cd0b7532b532f1335b335f3391339337cf37d138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7444 r) rfl
  let h7 := neg h (eq7443 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6820 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 4 10 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h12)
    (cut4_7_9_10s r h5)
    (cut4_5_9_7s r h7)
    (cut4_9_z_5s r 9 h13)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut10_9_z_up r 4 5)
    (cut7_4_10_9p r h15)
    (cut7_10_z_us r 10 4 h14)
    (cut7_5_10_us r 7 h8)
    (cut7_9_10_up r 5 h18)
    (cut5_4_7_9s r h6)
    (cut5_10_7_us r 4 h10)
    (cut5_7_z_10s r 7 h9)
    (cut5_9_7_us r 5 h11)
    (cut9_4_z_up r 5 9 h16)
    (cut9_10_z_up r 5 4)
    (cut9_7_z_10p r 5)
    (cut9_5_z_up r 5 7 h17)

theorem seed28485 (r : Model) : Yes (asgn r) (seeds 28485) :=
  moveClause r 28485 (sparseMask 0x51b05c405db06ed079107c70848086908ec09cd09d00b7532bf32e133df33e73407340937c737c9388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7440 r) rfl
  let h7 := neg h (eq7439 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h12)
    (cut4_7_8_10s r h5)
    (cut4_6_8_7s r h7)
    (cut4_8_z_6s r 8 h13)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut10_8_z_up r 4 6)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut6_4_7_8s r h6)
    (cut6_10_7_us r 4 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_4_z_us r 6 8 h16)
    (cut8_10_z_up r 6 4 h20)
    (cut8_7_z_10p r 6 h18)
    (cut8_6_z_us r 6 7 h15)

theorem seed28486 (r : Model) : Yes (asgn r) (seeds 28486) :=
  moveClause r 28486 (sparseMask 0x52105c205ec06ed079e07c70901096609cd0b7532c132f133e333e73407340937d337d538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7446 r) rfl
  let h7 := neg h (eq7445 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6820 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 4 10 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h12)
    (cut4_7_9_10s r h5)
    (cut4_6_9_7s r h7)
    (cut4_9_z_6s r 9 h13)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut10_9_z_up r 4 6)
    (cut7_4_10_9p r h15)
    (cut7_10_z_us r 10 4 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_9_10_up r 6 h18)
    (cut6_4_7_9s r h6)
    (cut6_10_7_us r 4 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_9_7_us r 6 h11)
    (cut9_4_z_up r 6 9 h16)
    (cut9_10_z_up r 6 4)
    (cut9_7_z_10p r 6)
    (cut9_6_z_up r 6 7 h17)

theorem seed28487 (r : Model) : Yes (asgn r) (seeds 28487) :=
  moveClause r 28487 (sparseMask 0x50f05db06f3077e079107c7083a0848086d08ec09cd09d00b7532c332d732d932fd33df33f536d336f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7317 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h12)
    (cut4_7_6_10s r h5)
    (cut4_8_6_7s r h6)
    (cut4_6_z_8s r 6 h11)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut10_6_z_up r 4 8)
    (cut7_4_10_us r 6 h9)
    (cut7_10_z_us r 10 4 h13)
    (cut7_8_10_up r 7 h19)
    (cut7_6_10_8p r h16)
    (cut8_4_z_us r 7 6 h15)
    (cut8_10_z_up r 7 4 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_6_z_us r 7 8 h14)
    (cut6_4_8_us r 6 h10)
    (cut6_10_8_us r 4 h7)
    (cut6_7_8_10p r h17)
    (cut6_8_z_7s r 8 h8)

theorem seed28488 (r : Model) : Yes (asgn r) (seeds 28488) :=
  moveClause r 28488 (sparseMask 0x52105c205da05ec07c70848086d08ec08f60909096e09cd09d00b7532df32f137d738e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7447 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq738 r) rfl
  let h11 := pos h (eq750 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h7)
    (cut4_7_9_10s r h5)
    (cut4_8_9_7s r h6)
    (cut4_9_z_8s r 9 h8)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut10_9_z_up r 4 8)
    (cut7_4_10_9p r h10)
    (cut7_10_z_us r 10 4 h9)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_4_z_9p r 7 h11)
    (cut8_10_z_up r 7 4 h17)
    (cut8_7_z_10p r 7 h13)
    (cut8_9_z_up r 7 8 h16)
    (cut9_4_z_up r 8 9 h12)
    (cut9_10_z_up r 8 4)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed28489 (r : Model) : Yes (asgn r) (seeds 28489) :=
  moveClause r 28489 (sparseMask 0x50f05ec06f9077c079e07c708380905096609cd0b7532c332e732e932fd33e3340336d536f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 4 10 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h12)
    (cut4_7_6_10s r h5)
    (cut4_9_6_7s r h6)
    (cut4_6_z_9s r 6 h11)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut10_6_z_up r 4 9)
    (cut7_4_10_us r 6 h9)
    (cut7_10_z_us r 10 4 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_6_10_9p r h15)
    (cut9_4_z_up r 7 6 h14)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)
    (cut9_6_z_up r 7 9 h16)
    (cut6_4_9_us r 6 h10)
    (cut6_10_9_us r 4 h7)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)

theorem seed28490 (r : Model) : Yes (asgn r) (seeds 28490) :=
  moveClause r 28490 (sparseMask 0x51b05c405da05ec07c7087308f609050966096e09cd0b7532e132ef37cb388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7441 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq739 r) rfl
  let h11 := pos h (eq750 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 4 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut4_9_8_7s r h6)
    (cut4_8_z_9s r 8 h7)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut10_8_z_up r 4 9)
    (cut7_4_10_8p r h10)
    (cut7_10_z_us r 10 4 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_4_z_up r 7 8 h12)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_4_9_up r 8 h11)
    (cut8_10_9_up r 4)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed28491 (r : Model) : Yes (asgn r) (seeds 28491) :=
  moveClause r 28491 (sparseMask 0x5100ff01a601a7059905d8068506be09bf09d00b750b8130f330fb31bf31c132b733333335339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6854 r) rfl
  let h8 := neg h (eq6853 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 8 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut4_0_5_8s r h7)
    (cut4_5_z_us r 5 0 h15)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_0_z_up r 4 8)
    (cut10_5_z_up r 4 0)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_0_10_up r 8 h17)
    (cut8_5_10_up r 0 h19)
    (cut0_4_8_5s r h8)
    (cut0_10_8_us r 4 h10)
    (cut0_8_z_10s r 8 h11)
    (cut0_5_8_us r 0 h13)
    (cut5_4_z_us r 0 5 h16)
    (cut5_10_z_us r 0 4 h14)
    (cut5_8_z_10s r 0 h6)
    (cut5_0_z_8s r 0 h12)

theorem seed28492 (r : Model) : Yes (asgn r) (seeds 28492) :=
  moveClause r 28492 (sparseMask 0xff01a701f102c0059905d8068506be09bf09d00a1d0b75319f31a331c3322332b73397350f351135f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 8 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_1_z_up r 4 8)
    (cut10_5_z_up r 4 1)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_1_10_up r 8 h17)
    (cut8_5_10_up r 1 h19)
    (cut1_4_8_5s r h7)
    (cut1_10_8_us r 4 h11)
    (cut1_8_z_10s r 8 h10)
    (cut1_5_8_us r 1 h13)
    (cut5_4_z_us r 1 5 h16)
    (cut5_10_z_us r 1 4 h14)
    (cut5_8_z_10s r 1 h8)
    (cut5_1_z_8s r 1 h12)

theorem seed28493 (r : Model) : Yes (asgn r) (seeds 28493) :=
  moveClause r 28493 (sparseMask 0xff01a7030503ce059905d8068506be09bf09d00a8b0b7531a131a531c5322532b733973567356935f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 8 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_2_z_up r 4 8)
    (cut10_5_z_up r 4 2)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_2_10_up r 8 h17)
    (cut8_5_10_up r 2 h19)
    (cut2_4_8_5s r h7)
    (cut2_10_8_us r 4 h11)
    (cut2_8_z_10s r 8 h10)
    (cut2_5_8_us r 2 h13)
    (cut5_4_z_us r 2 5 h16)
    (cut5_10_z_us r 2 4 h14)
    (cut5_8_z_10s r 2 h8)
    (cut5_2_z_8s r 2 h12)

theorem seed28494 (r : Model) : Yes (asgn r) (seeds 28494) :=
  moveClause r 28494 (sparseMask 0x10301a7030503ce05b105d8075b078e09c709d00a970b7531a931ad31c5322532c3340d3665366736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7263 r) rfl
  let h7 := neg h (eq7262 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 8 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h9)
    (cut4_8_6_10s r h5)
    (cut4_2_6_8s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut10_2_z_up r 4 8)
    (cut10_6_z_up r 4 2)
    (cut8_4_10_up r 6 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_2_10_up r 8 h17)
    (cut8_6_10_up r 2 h19)
    (cut2_4_8_6s r h7)
    (cut2_10_8_us r 4 h11)
    (cut2_8_z_10s r 8 h10)
    (cut2_6_8_us r 2 h13)
    (cut6_4_z_us r 2 6 h16)
    (cut6_10_z_us r 2 4 h14)
    (cut6_8_z_10s r 2 h8)
    (cut6_2_z_8s r 2 h12)

theorem seed28495 (r : Model) : Yes (asgn r) (seeds 28495) :=
  moveClause r 28495 (sparseMask 0xff01a7041304d6059905d8068506be09bf09d00aed0b75326f3271327d32ab32b7339735ab35ad35f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq7170 r) rfl
  let h7 := neg h (eq7169 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 8 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut4_3_5_8s r h6)
    (cut4_5_z_us r 5 3 h15)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_3_z_up r 4 8)
    (cut10_5_z_up r 4 3)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)
    (cut8_3_10_up r 8 h17)
    (cut8_5_10_up r 3 h19)
    (cut3_4_8_5s r h7)
    (cut3_10_8_us r 4 h11)
    (cut3_8_z_10s r 8 h10)
    (cut3_5_8_us r 3 h13)
    (cut5_4_z_us r 3 5 h16)
    (cut5_10_z_us r 3 4 h14)
    (cut5_8_z_10s r 3 h8)
    (cut5_3_z_8s r 3 h12)

theorem seed28496 (r : Model) : Yes (asgn r) (seeds 28496) :=
  moveClause r 28496 (sparseMask 0x52105ec061506be06d0087908fd09d00b7532b532f1336f337333973877387938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7528 r) rfl
  let h7 := neg h (eq7527 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h11)
    (cut4_8_9_10s r h5)
    (cut4_5_9_8s r h7)
    (cut4_9_z_5s r 9 h12)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut10_5_z_up r 4 8)
    (cut10_9_z_up r 4 5)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)
    (cut8_5_10_up r 8 h14)
    (cut8_9_10_up r 5)
    (cut5_4_8_9s r h6)
    (cut5_10_8_us r 4 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_9_8_us r 5 h10)
    (cut9_4_z_up r 5 9 h13)
    (cut9_10_z_up r 5 4)
    (cut9_8_z_10p r 5)
    (cut9_5_z_up r 5 8 h15)

theorem seed28497 (r : Model) : Yes (asgn r) (seeds 28497) :=
  moveClause r 28497 (sparseMask 0x52105ec06f3078e079e0879090109d00b7532c132f133f133f5340d387b387d38e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h11)
    (cut4_8_9_10s r h5)
    (cut4_6_9_8s r h7)
    (cut4_9_z_6s r 9 h12)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut10_6_z_up r 4 8)
    (cut10_9_z_up r 4 6)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)
    (cut8_6_10_up r 8 h14)
    (cut8_9_10_up r 6)
    (cut6_4_8_9s r h6)
    (cut6_10_8_us r 4 h9)
    (cut6_8_z_10s r 8 h8)
    (cut6_9_8_us r 6 h10)
    (cut9_4_z_up r 6 9 h13)
    (cut9_10_z_up r 6 4)
    (cut9_8_z_10p r 6)
    (cut9_6_z_up r 6 8 h15)

theorem seed28498 (r : Model) : Yes (asgn r) (seeds 28498) :=
  moveClause r 28498 (sparseMask 0x52105c605ec07bb08480856087908ec0905096809cc09d00b7532cf32f1387f38e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := pos h (eq740 r) rfl
  let h10 := pos h (eq759 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h7)
    (cut4_8_9_10s r h5)
    (cut4_7_9_8s r h6)
    (cut4_9_z_7s r 9 h8)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut10_9_z_up r 4 7)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_4_8_9p r h9)
    (cut7_10_8_up r 4 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_4_z_up r 7 9 h10)
    (cut9_10_z_up r 7 4)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed28499 (r : Model) : Yes (asgn r) (seeds 28499) :=
  moveClause r 28499 (sparseMask 0x50f05d805ec06f9079e087908de090909d00b7532c332e732e933f1340336df36f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7323 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h11)
    (cut4_8_6_10s r h5)
    (cut4_9_6_8s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut10_6_z_up r 4 9)
    (cut8_4_10_up r 6 h12)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut9_4_z_up r 8 6 h13)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h14)
    (cut6_4_9_us r 6 h9)
    (cut6_10_9_us r 4 h7)
    (cut6_8_9_10p r h15)
    (cut6_9_z_8s r 9 h8)

theorem seed28500 (r : Model) : Yes (asgn r) (seeds 28500) :=
  moveClause r 28500 (sparseMask 0x51505d805ec07c1085608790909096809ca09d00b7532d132eb32ed37cb37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7441 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := pos h (eq749 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_7_us r 4 h9)
    (cut4_8_7_10s r h5)
    (cut4_9_7_8s r h6)
    (cut4_7_z_9s r 7 h8)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut10_7_z_up r 4 9)
    (cut8_4_10_up r 7 h10)
    (cut8_10_z_up r 10 4 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_4_z_up r 8 7 h11)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_4_9_us r 7 h7)
    (cut7_10_9_up r 4 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed28501 (r : Model) : Yes (asgn r) (seeds 28501) :=
  moveClause r 28501 (sparseMask 0x5b00ff01bd0599068509bf0b750b8130fd310531f331f532b733373339339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6856 r) rfl
  let h8 := neg h (eq6855 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 9 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut4_0_5_9s r h7)
    (cut4_5_z_us r 5 0 h15)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_5_z_up r 4 0)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut0_4_9_5s r h8)
    (cut0_10_9_us r 4 h10)
    (cut0_9_z_10s r 9 h11)
    (cut0_5_9_us r 0 h13)
    (cut5_4_z_us r 0 5 h16)
    (cut5_10_z_us r 0 4 h14)
    (cut5_9_z_10s r 0 h6)
    (cut5_0_z_9s r 0 h12)

theorem seed28502 (r : Model) : Yes (asgn r) (seeds 28502) :=
  moveClause r 28502 (sparseMask 0x5b010301bd05b1075b09c70b750bc7313d314531f331f532c333c533c7341136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAlt r.q 4 10 9 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h9)
    (cut4_9_6_10s r h5)
    (cut4_0_6_9s r h7)
    (cut4_6_z_us r 6 0 h15)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut10_0_z_up r 4 9)
    (cut10_6_z_up r 4 0)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut0_4_9_6s r h8)
    (cut0_10_9_us r 4 h10)
    (cut0_9_z_10s r 9 h11)
    (cut0_6_9_us r 0 h13)
    (cut6_4_z_us r 0 6 h16)
    (cut6_10_z_us r 0 4 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_0_z_9s r 0 h12)

theorem seed28503 (r : Model) : Yes (asgn r) (seeds 28503) :=
  moveClause r 28503 (sparseMask 0xff01bd01f70599068509bf0a1d0b7531d731db31f7322732b7339b3523352535f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq7102 r) rfl
  let h7 := neg h (eq7101 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 9 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut4_1_5_9s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_1_z_up r 4 9)
    (cut10_5_z_up r 4 1)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut1_4_9_5s r h7)
    (cut1_10_9_us r 4 h11)
    (cut1_9_z_10s r 9 h10)
    (cut1_5_9_us r 1 h13)
    (cut5_4_z_us r 1 5 h16)
    (cut5_10_z_us r 1 4 h14)
    (cut5_9_z_10s r 1 h8)
    (cut5_1_z_9s r 1 h12)

theorem seed28504 (r : Model) : Yes (asgn r) (seeds 28504) :=
  moveClause r 28504 (sparseMask 0xff01bd030b0599068509bf0a8b0b7531d931dd31f9322932b7339b3577357935f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq7144 r) rfl
  let h7 := neg h (eq7143 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 9 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut4_2_5_9s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_2_z_up r 4 9)
    (cut10_5_z_up r 4 2)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut2_4_9_5s r h7)
    (cut2_10_9_us r 4 h11)
    (cut2_9_z_10s r 9 h10)
    (cut2_5_9_us r 2 h13)
    (cut5_4_z_us r 2 5 h16)
    (cut5_10_z_us r 2 4 h14)
    (cut5_9_z_10s r 2 h8)
    (cut5_2_z_9s r 2 h12)

theorem seed28505 (r : Model) : Yes (asgn r) (seeds 28505) :=
  moveClause r 28505 (sparseMask 0x10301bd030b05b1075b09c70a970b7531e131e531f9322932c334113677367936f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7272 r) rfl
  let h7 := neg h (eq7271 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAlt r.q 4 10 9 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h9)
    (cut4_9_6_10s r h5)
    (cut4_2_6_9s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut10_2_z_up r 4 9)
    (cut10_6_z_up r 4 2)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut2_4_9_6s r h7)
    (cut2_10_9_us r 4 h11)
    (cut2_9_z_10s r 9 h10)
    (cut2_6_9_us r 2 h13)
    (cut6_4_z_us r 2 6 h16)
    (cut6_10_z_us r 2 4 h14)
    (cut6_9_z_10s r 2 h8)
    (cut6_2_z_9s r 2 h12)

theorem seed28506 (r : Model) : Yes (asgn r) (seeds 28506) :=
  moveClause r 28506 (sparseMask 0xff01bd04190599068509bf0aed0b7532873289329532ad32b7339b35b735b935f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq7176 r) rfl
  let h7 := neg h (eq7175 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 9 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut4_3_5_9s r h6)
    (cut4_5_z_us r 5 3 h15)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_3_z_up r 4 9)
    (cut10_5_z_up r 4 3)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut3_4_9_5s r h7)
    (cut3_10_9_us r 4 h11)
    (cut3_9_z_10s r 9 h10)
    (cut3_5_9_us r 3 h13)
    (cut5_4_z_us r 3 5 h16)
    (cut5_10_z_us r 3 4 h14)
    (cut5_9_z_10s r 3 h8)
    (cut5_3_z_9s r 3 h12)

theorem seed28507 (r : Model) : Yes (asgn r) (seeds 28507) :=
  moveClause r 28507 (sparseMask 0xff01bd060906f90b7532b732b932bb32e9334d337733793403341135e735f5370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6816 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6791 r) rfl
  fiveTestAlt r.q 4 10 9 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h16)
    (cut4_9_5_10s r h6)
    (cut4_6_5_9s r h7)
    (cut4_5_z_6s r 5 h15)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut10_5_z_up r 4 6)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut6_4_9_us r 5 h13)
    (cut6_10_9_us r 4 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut5_4_6_us r 5 h14)
    (cut5_10_6_us r 4 h12)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)

theorem seed28508 (r : Model) : Yes (asgn r) (seeds 28508) :=
  moveClause r 28508 (sparseMask 0x51505c706f907b5090f096609cd0b7532bd32d133f933fb3403341137d337d537e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7446 r) rfl
  let h7 := neg h (eq7445 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 4 10 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_7_us r 4 h12)
    (cut4_9_7_10s r h5)
    (cut4_6_7_9s r h7)
    (cut4_7_z_6s r 7 h13)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut10_7_z_up r 4 6)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut6_4_9_7s r h6)
    (cut6_10_9_us r 4 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_7_9_us r 6 h11)
    (cut7_4_z_us r 6 7 h15)
    (cut7_10_z_us r 6 4 h14)
    (cut7_9_z_10p r 6 h16)
    (cut7_6_z_9s r 6 h10)

theorem seed28509 (r : Model) : Yes (asgn r) (seeds 28509) :=
  moveClause r 28509 (sparseMask 0x51b05db06f907900869090f09d00b7532bf32e133ff34033411387b387d388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h11)
    (cut4_9_8_10s r h5)
    (cut4_6_8_9s r h7)
    (cut4_8_z_6s r 8 h12)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut10_8_z_up r 4 6)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_4_9_8s r h6)
    (cut6_10_9_us r 4 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut8_4_z_us r 6 8 h13)
    (cut8_10_z_up r 6 4 h15)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)

theorem seed28510 (r : Model) : Yes (asgn r) (seeds 28510) :=
  moveClause r 28510 (sparseMask 0xff01bd060f07c1096609ca0b7532b732c532c732ed335f337d337f35e935f537fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7200 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6791 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 4 10 9 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h14)
    (cut4_9_5_10s r h6)
    (cut4_7_5_9s r h7)
    (cut4_5_z_7s r 5 h13)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_5_z_up r 4 7)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut9_5_10_up r 7)
    (cut7_4_9_us r 5 h11)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_5_9_us r 7 h8)
    (cut5_4_7_us r 5 h12)
    (cut5_10_7_us r 4 h10)
    (cut5_9_7_10s r h5)
    (cut5_7_z_9s r 7 h9)

theorem seed28511 (r : Model) : Yes (asgn r) (seeds 28511) :=
  moveClause r 28511 (sparseMask 0x50f06ed07c1090f095e096609ca0b7532c332c932cb32ed33e733f933fb36e736f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7327 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 4 10 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h13)
    (cut4_9_6_10s r h5)
    (cut4_7_6_9s r h6)
    (cut4_6_z_7s r 6 h12)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_6_z_up r 4 7)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut7_4_9_us r 6 h10)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h7)
    (cut6_4_7_us r 6 h11)
    (cut6_10_7_us r 4 h9)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h8)

theorem seed28512 (r : Model) : Yes (asgn r) (seeds 28512) :=
  moveClause r 28512 (sparseMask 0x51b05c605db07c1084a086d08ee090f096609ca09d00b7532cd32e1387f388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq751 r) rfl
  let h10 := pos h (eq740 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h7)
    (cut4_9_8_10s r h5)
    (cut4_7_8_9s r h6)
    (cut4_8_z_7s r 8 h8)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut10_8_z_up r 4 7)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut7_4_9_8p r h10)
    (cut7_10_9_up r 4 h14)
    (cut7_9_z_10p r 9 h13)
    (cut7_8_9_up r 7 h12)
    (cut8_4_z_us r 7 8 h9)
    (cut8_10_z_up r 7 4 h15)
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h11)

theorem seed28513 (r : Model) : Yes (asgn r) (seeds 28513) :=
  moveClause r 28513 (sparseMask 0xff01bd05da061506c008730b7532b732d332d53373338335eb35f5389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7201 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAlt r.q 4 10 9 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_9_5_10s r h6)
    (cut4_8_5_9s r h7)
    (cut4_5_z_8s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut10_5_z_up r 4 8)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_8_10_up r 9)
    (cut9_5_10_up r 8)
    (cut8_4_9_up r 5 h13)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)
    (cut8_5_9_up r 8 h14)
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h9)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)

theorem seed28514 (r : Model) : Yes (asgn r) (seeds 28514) :=
  moveClause r 28514 (sparseMask 0x2d00dd0131016d0299042304af069b07030745076f0a4f0ac10af9306f307530cf30d330df30e330e73121312532453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 5 1 0 3 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_1_6_us r 5 h7)
    (cut5_0_6_us r 1 h9)
    (cut5_3_6_us r 0 h5)
    (cut5_6_z_us r 6 3 h16)
    (cut1_5_z_6s r 5 h8)
    (cut1_0_5_us r 1 h14)
    (cut1_3_5_us r 0 h13)
    (cut1_6_5_us r 3 h10)
    (cut0_5_z_6s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut0_3_z_us r 1 0 h21)
    (cut0_6_z_us r 1 3 h18)
    (cut3_5_z_6s r 0 h6)
    (cut3_1_z_5s r 0 h12)
    (cut3_0_z_us r 0 1 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut6_5_z_us r 3 6 h19)
    (cut6_1_z_us r 3 5 h22)
    (cut6_0_z_us r 3 1 h23)
    (cut6_3_z_us r 3 0 h20)

theorem seed28515 (r : Model) : Yes (asgn r) (seeds 28515) :=
  moveClause r 28515 (sparseMask 0x2d0117013d01c002d4052b05ec06d00913094b09570a4f0b230b71306f307530d730db30fd3101310531d731db32e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAdj r.q 5 1 0 4 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_1_9_us r 5 h7)
    (cut5_0_9_us r 1 h9)
    (cut5_4_9_us r 0 h5)
    (cut5_9_z_us r 9 4 h16)
    (cut1_5_z_9s r 5 h8)
    (cut1_0_5_us r 1 h14)
    (cut1_4_5_us r 0 h13)
    (cut1_9_5_us r 4 h10)
    (cut0_5_z_9s r 1 h11)
    (cut0_1_z_5s r 1 h15)
    (cut0_4_z_us r 1 0 h19)
    (cut0_9_z_us r 1 4 h18)
    (cut4_5_z_9s r 0 h6)
    (cut4_1_z_5s r 0 h12)
    (cut4_0_z_us r 0 1 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut9_5_z_up r 4 9 h24)
    (cut9_1_z_up r 4 5 h22)
    (cut9_0_z_up r 4 1 h21)
    (cut9_4_z_up r 4 0 h23)

theorem seed28516 (r : Model) : Yes (asgn r) (seeds 28516) :=
  moveClause r 28516 (sparseMask 0x8b00dd0131016d03a7042304af069b07030745076f09d10ac10af93071307730d130d530df30e530e73123312732453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 5 2 0 3 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_6_us r 5 h7)
    (cut5_0_6_us r 2 h9)
    (cut5_3_6_us r 0 h5)
    (cut5_6_z_us r 6 3 h16)
    (cut2_5_z_6s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_6_5_us r 3 h10)
    (cut0_5_z_6s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_3_z_us r 2 0 h21)
    (cut0_6_z_us r 2 3 h18)
    (cut3_5_z_6s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut3_0_z_us r 0 2 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut6_5_z_us r 3 6 h19)
    (cut6_2_z_us r 3 5 h22)
    (cut6_0_z_us r 3 2 h23)
    (cut6_3_z_us r 3 0 h20)

theorem seed28517 (r : Model) : Yes (asgn r) (seeds 28517) :=
  moveClause r 28517 (sparseMask 0x8b00dd0135018f03bd042304c506af07cb0807082d09d10ac10b033071307730d130d530e930ef30f1316331673259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 5 2 0 3 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_7_us r 5 h7)
    (cut5_0_7_us r 2 h9)
    (cut5_3_7_us r 0 h5)
    (cut5_7_z_us r 7 3 h16)
    (cut2_5_z_7s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_7_5_us r 3 h10)
    (cut0_5_z_7s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_3_z_us r 2 0 h21)
    (cut0_7_z_us r 2 3 h18)
    (cut3_5_z_7s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut3_0_z_us r 0 2 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut7_5_z_us r 3 7 h19)
    (cut7_2_z_us r 3 5 h22)
    (cut7_0_z_us r 3 2 h23)
    (cut7_3_z_us r 3 0 h20)

theorem seed28518 (r : Model) : Yes (asgn r) (seeds 28518) :=
  moveClause r 28518 (sparseMask 0x8b00dd013901ab03d1042304d906c1087d08b308d509d10ac10b0b3071307730d130d530f330f930fb31a131a5326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 5 2 0 3 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_8_us r 5 h7)
    (cut5_0_8_us r 2 h9)
    (cut5_3_8_us r 0 h5)
    (cut5_8_z_us r 8 3 h16)
    (cut2_5_z_8s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_3_5_us r 0 h13)
    (cut2_8_5_us r 3 h10)
    (cut0_5_z_8s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_3_z_us r 2 0 h21)
    (cut0_8_z_us r 2 3 h18)
    (cut3_5_z_8s r 0 h6)
    (cut3_2_z_5s r 0 h12)
    (cut3_0_z_us r 0 2 h24)
    (cut3_8_z_us r 0 3 h17)
    (cut8_5_z_us r 3 8 h19)
    (cut8_2_z_us r 3 5 h22)
    (cut8_0_z_us r 3 2 h23)
    (cut8_3_z_us r 3 0 h20)

theorem seed28519 (r : Model) : Yes (asgn r) (seeds 28519) :=
  moveClause r 28519 (sparseMask 0x8b01170131016d03a7052b05b1069b0703075b076f09d10b230b593071307730d930dd30df30e530e73123312732b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6591 r) rfl
  let h8 := neg h (eq6589 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 5 2 0 4 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_6_us r 5 h7)
    (cut5_0_6_us r 2 h9)
    (cut5_4_6_us r 0 h5)
    (cut5_6_z_us r 6 4 h16)
    (cut2_5_z_6s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_6_5_us r 4 h10)
    (cut0_5_z_6s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_4_z_us r 2 0 h21)
    (cut0_6_z_us r 2 4 h18)
    (cut4_5_z_6s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut4_0_z_us r 0 2 h24)
    (cut4_6_z_us r 0 4 h17)
    (cut6_5_z_us r 4 6 h19)
    (cut6_2_z_us r 4 5 h22)
    (cut6_0_z_us r 4 2 h23)
    (cut6_4_z_us r 4 0 h20)

theorem seed28520 (r : Model) : Yes (asgn r) (seeds 28520) :=
  moveClause r 28520 (sparseMask 0x8b01170135018f03bd052b05c706af07cb081b082d09d10b230b633071307730d930dd30e930ef30f13163316732c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 5 2 0 4 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_7_us r 5 h7)
    (cut5_0_7_us r 2 h9)
    (cut5_4_7_us r 0 h5)
    (cut5_7_z_us r 7 4 h16)
    (cut2_5_z_7s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_7_5_us r 4 h10)
    (cut0_5_z_7s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_4_z_us r 2 0 h21)
    (cut0_7_z_us r 2 4 h18)
    (cut4_5_z_7s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut4_0_z_us r 0 2 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut7_5_z_us r 4 7 h19)
    (cut7_2_z_us r 4 5 h22)
    (cut7_0_z_us r 4 2 h23)
    (cut7_4_z_us r 4 0 h20)

theorem seed28521 (r : Model) : Yes (asgn r) (seeds 28521) :=
  moveClause r 28521 (sparseMask 0x8b0117013901ab03d1052b05db06c1087d08c508d509d10b230b6b3071307730d930dd30f330f930fb31a131a532d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 5 2 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_8_us r 5 h7)
    (cut5_0_8_us r 2 h9)
    (cut5_4_8_us r 0 h5)
    (cut5_8_z_us r 8 4 h16)
    (cut2_5_z_8s r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_4_5_us r 0 h13)
    (cut2_8_5_us r 4 h10)
    (cut0_5_z_8s r 2 h11)
    (cut0_2_z_5s r 2 h15)
    (cut0_4_z_us r 2 0 h21)
    (cut0_8_z_us r 2 4 h18)
    (cut4_5_z_8s r 0 h6)
    (cut4_2_z_5s r 0 h12)
    (cut4_0_z_us r 0 2 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut8_5_z_us r 4 8 h19)
    (cut8_2_z_us r 4 5 h22)
    (cut8_0_z_us r 4 2 h23)
    (cut8_4_z_us r 4 0 h20)

theorem seed28522 (r : Model) : Yes (asgn r) (seeds 28522) :=
  moveClause r 28522 (sparseMask 0x8b014102670547099109b509bf0a0d0a5f0b7530d930dd310d320b320d320f3211322b322d32f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTestAdj r.q 5 2 1 4 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_10_us r 5 h9)
    (cut5_1_10_us r 2 h10)
    (cut5_4_10_us r 1 h5)
    (cut5_10_z_us r 10 4 h16)
    (cut2_5_z_10s r 5 h11)
    (cut2_1_5_us r 2 h7)
    (cut2_4_5_us r 1 h15)
    (cut2_10_5_us r 4 h13)
    (cut1_5_z_10s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut1_4_z_us r 2 1 h19)
    (cut1_10_z_us r 2 4 h18)
    (cut4_5_z_10s r 1 h6)
    (cut4_2_z_5s r 1 h14)
    (cut4_1_z_us r 1 2 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut10_5_z_up r 4 10)
    (cut10_2_z_up r 4 5)
    (cut10_1_z_up r 4 2)
    (cut10_4_z_up r 4 1)

theorem seed28523 (r : Model) : Yes (asgn r) (seeds 28523) :=
  moveClause r 28523 (sparseMask 0x8b013106ff099109c70a4d0a5f310d3121312331253127321332173219322b322d334d338b338d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 5 2 1 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_2_6_us r 5 h14)
    (cut5_1_6_us r 2 h15)
    (cut5_10_6_us r 1 h8)
    (cut5_6_z_10s r 6 h7)
    (cut2_5_z_6s r 5 h16)
    (cut2_1_5_us r 2 h9)
    (cut2_10_5_us r 1 h18)
    (cut2_6_5_10s r h5)
    (cut1_5_z_6s r 2 h17)
    (cut1_2_z_5s r 2 h10)
    (cut1_10_z_us r 2 1 h20)
    (cut1_6_z_10s r 2 h13)
    (cut10_5_z_up r 1 6)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)
    (cut10_6_z_up r 1 10)
    (cut6_5_10_us r 6 h6)
    (cut6_2_10_us r 5 h11)
    (cut6_1_10_us r 2 h12)
    (cut6_10_z_us r 10 1 h19)

theorem seed28524 (r : Model) : Yes (asgn r) (seeds 28524) :=
  moveClause r 28524 (sparseMask 0x8b013103bd04c506af06ed07810807083d0a6d0b0330d130d530ef31233127316f32453247325d325f334133513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAdj r.q 5 2 3 7 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_7_6_us r 3 h8)
    (cut5_6_z_7s r 6 h7)
    (cut2_5_z_6s r 5 h15)
    (cut2_3_5_us r 2 h18)
    (cut2_7_5_us r 3 h16)
    (cut2_6_5_7s r h5)
    (cut3_5_z_6s r 2 h12)
    (cut3_2_z_5s r 2 h17)
    (cut3_7_z_us r 2 3 h20)
    (cut3_6_z_7s r 2 h10)
    (cut7_5_z_us r 3 6 h22)
    (cut7_2_z_us r 3 5 h24)
    (cut7_3_z_us r 3 2 h23)
    (cut7_6_z_us r 3 7 h21)
    (cut6_5_7_us r 6 h6)
    (cut6_2_7_us r 5 h13)
    (cut6_3_7_us r 2 h9)
    (cut6_7_z_us r 7 3 h19)

theorem seed28525 (r : Model) : Yes (asgn r) (seeds 28525) :=
  moveClause r 28525 (sparseMask 0x8b013106ff09a909c70a6d0b1530d130d5310d3123312732193245324732a332a5334d338b338d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAdj r.q 5 2 3 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_10_6_us r 3 h8)
    (cut5_6_z_10s r 6 h7)
    (cut2_5_z_6s r 5 h15)
    (cut2_3_5_us r 2 h18)
    (cut2_10_5_us r 3 h16)
    (cut2_6_5_10s r h5)
    (cut3_5_z_6s r 2 h12)
    (cut3_2_z_5s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut3_6_z_10s r 2 h10)
    (cut10_5_z_up r 3 6)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut6_5_10_us r 6 h6)
    (cut6_2_10_us r 5 h13)
    (cut6_3_10_us r 2 h9)
    (cut6_10_z_us r 10 3 h19)

theorem seed28526 (r : Model) : Yes (asgn r) (seeds 28526) :=
  moveClause r 28526 (sparseMask 0x8b013503e205ec06d007c10856094b09690a7d0b7130d930dd31033163316731ed32c532c732eb32ed335b337d337f357d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7146 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 5 2 4 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_2_7_us r 5 h14)
    (cut5_4_7_us r 2 h11)
    (cut5_9_7_us r 4 h8)
    (cut5_7_z_9s r 7 h7)
    (cut2_5_z_7s r 5 h15)
    (cut2_4_5_us r 2 h18)
    (cut2_9_5_us r 4 h16)
    (cut2_7_5_9s r h5)
    (cut4_5_z_7s r 2 h12)
    (cut4_2_z_5s r 2 h17)
    (cut4_9_z_us r 2 4 h20)
    (cut4_7_z_9s r 2 h10)
    (cut9_5_z_up r 4 7 h23)
    (cut9_2_z_up r 4 5 h21)
    (cut9_4_z_up r 4 2 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_5_9_us r 7 h6)
    (cut7_2_9_us r 5 h13)
    (cut7_4_9_us r 2 h9)
    (cut7_9_z_us r 9 4 h19)

theorem seed28527 (r : Model) : Yes (asgn r) (seeds 28527) :=
  moveClause r 28527 (sparseMask 0x8b013106ff09b509c70a7d0b7530d930dd310d31233127321932b932bb32f732f9334d338b338d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTestAdj r.q 5 2 4 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_2_6_us r 5 h14)
    (cut5_4_6_us r 2 h11)
    (cut5_10_6_us r 4 h8)
    (cut5_6_z_10s r 6 h7)
    (cut2_5_z_6s r 5 h15)
    (cut2_4_5_us r 2 h18)
    (cut2_10_5_us r 4 h16)
    (cut2_6_5_10s r h5)
    (cut4_5_z_6s r 2 h12)
    (cut4_2_z_5s r 2 h17)
    (cut4_10_z_us r 2 4 h20)
    (cut4_6_z_10s r 2 h10)
    (cut10_5_z_up r 4 6)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut6_5_10_us r 6 h6)
    (cut6_2_10_us r 5 h13)
    (cut6_4_10_us r 2 h9)
    (cut6_10_z_us r 10 4 h19)

theorem seed28528 (r : Model) : Yes (asgn r) (seeds 28528) :=
  moveClause r 28528 (sparseMask 0x8b013103a703d1041304d9069b06c1076f079108b308e30aa90af930e530f9312331273273327533453563356536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAdj r.q 5 2 8 3 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_6_us r 5 h12)
    (cut5_8_6_us r 2 h9)
    (cut5_3_6_8s r h5)
    (cut5_6_z_us r 6 3 h19)
    (cut2_5_z_6s r 5 h13)
    (cut2_8_5_us r 2 h14)
    (cut2_3_5_8s r h8)
    (cut2_6_5_us r 3 h15)
    (cut8_5_z_us r 2 6 h20)
    (cut8_2_z_us r 2 5 h23)
    (cut8_3_z_us r 2 8 h22)
    (cut8_6_z_us r 2 3 h18)
    (cut3_5_8_6s r h6)
    (cut3_2_8_5s r h7)
    (cut3_8_z_us r 8 2 h17)
    (cut3_6_8_us r 3 h11)
    (cut6_5_z_us r 3 6 h21)
    (cut6_2_z_us r 3 5 h24)
    (cut6_8_z_us r 3 2 h16)
    (cut6_3_z_8s r 3 h10)

theorem seed28529 (r : Model) : Yes (asgn r) (seeds 28529) :=
  moveClause r 28529 (sparseMask 0x8b013103a703e2041904ea069b06d0076f079e093d09610aaf0af930e5310331233127328b328d33493573357536b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7142 r) rfl
  let h8 := neg h (eq7141 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 2 9 3 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_6_us r 5 h12)
    (cut5_9_6_us r 2 h9)
    (cut5_3_6_9s r h5)
    (cut5_6_z_us r 6 3 h18)
    (cut2_5_z_6s r 5 h13)
    (cut2_9_5_us r 2 h14)
    (cut2_3_5_9s r h8)
    (cut2_6_5_us r 3 h15)
    (cut9_5_z_up r 2 6 h23)
    (cut9_2_z_up r 2 5 h21)
    (cut9_3_z_up r 2 9 h22)
    (cut9_6_z_up r 2 3 h24)
    (cut3_5_9_6s r h6)
    (cut3_2_9_5s r h7)
    (cut3_9_z_us r 9 2 h17)
    (cut3_6_9_us r 3 h11)
    (cut6_5_z_us r 3 6 h19)
    (cut6_2_z_us r 3 5 h20)
    (cut6_9_z_us r 3 2 h16)
    (cut6_3_z_9s r 3 h10)

theorem seed28530 (r : Model) : Yes (asgn r) (seeds 28530) :=
  moveClause r 28530 (sparseMask 0x8b014103e206aa07c108560969097909ca0aaf310331ed320d3211335f339b3561357d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7146 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 5 2 9 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_10_us r 5 h10)
    (cut5_9_10_us r 2 h8)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h9)
    (cut2_5_z_10s r 5 h11)
    (cut2_9_5_us r 2 h13)
    (cut2_7_5_9s r h6)
    (cut2_10_5_7s r h7)
    (cut9_5_z_10p r 2)
    (cut9_2_z_up r 2 5 h15)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut7_5_9_10p r h16)
    (cut7_2_9_us r 5 h12)
    (cut7_9_z_us r 9 2 h14)
    (cut7_10_9_up r 7 h18)
    (cut10_5_z_up r 7 10)
    (cut10_2_z_up r 7 5)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed28531 (r : Model) : Yes (asgn r) (seeds 28531) :=
  moveClause r 28531 (sparseMask 0x8b013d03e2041f06d0095709a90ab30b113103310d31d931dd32ad33873583358538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAdj r.q 5 2 10 3 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_2_9_us r 5 h11)
    (cut5_10_9_us r 2 h9)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)
    (cut2_5_z_9s r 5 h12)
    (cut2_10_5_us r 2 h13)
    (cut2_3_5_10s r h8)
    (cut2_9_5_us r 3 h14)
    (cut10_5_z_up r 2 9)
    (cut10_2_z_up r 2 5)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut3_5_10_9s r h6)
    (cut3_2_10_5s r h7)
    (cut3_10_z_us r 10 2 h15)
    (cut3_9_10_us r 3 h10)
    (cut9_5_z_up r 3 9 h18)
    (cut9_2_z_up r 3 5 h17)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)

theorem seed28532 (r : Model) : Yes (asgn r) (seeds 28532) :=
  moveClause r 28532 (sparseMask 0xc5013101ab04d906c106f30791087d08e309e90c4d3073307930df30e73133313b323732453247327533453363336535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7171 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 5 3 0 8 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_0_6_us r 3 h15)
    (cut5_8_6_us r 0 h8)
    (cut5_6_z_8s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_0_5_us r 3 h17)
    (cut3_8_5_us r 0 h12)
    (cut3_6_5_8s r h5)
    (cut0_5_z_6s r 3 h16)
    (cut0_3_z_5s r 3 h18)
    (cut0_8_z_us r 3 0 h20)
    (cut0_6_z_8s r 3 h14)
    (cut8_5_z_us r 0 6 h22)
    (cut8_3_z_us r 0 5 h23)
    (cut8_0_z_us r 0 3 h24)
    (cut8_6_z_us r 0 8 h21)
    (cut6_5_8_us r 6 h6)
    (cut6_3_8_us r 5 h9)
    (cut6_0_8_us r 3 h13)
    (cut6_8_z_us r 8 0 h19)

theorem seed28533 (r : Model) : Yes (asgn r) (seeds 28533) :=
  moveClause r 28533 (sparseMask 0xc5013101c004ea06d006f9079e0913096109e90c8d3073307930df30e7313d3145323932453247328d33493377337935bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7177 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 3 0 9 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_0_6_us r 3 h15)
    (cut5_9_6_us r 0 h8)
    (cut5_6_z_9s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_0_5_us r 3 h17)
    (cut3_9_5_us r 0 h12)
    (cut3_6_5_9s r h5)
    (cut0_5_z_6s r 3 h16)
    (cut0_3_z_5s r 3 h18)
    (cut0_9_z_us r 3 0 h20)
    (cut0_6_z_9s r 3 h14)
    (cut9_5_z_up r 0 6 h23)
    (cut9_3_z_up r 0 5 h22)
    (cut9_0_z_up r 0 3 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut6_5_9_us r 6 h6)
    (cut6_3_9_us r 5 h9)
    (cut6_0_9_us r 3 h13)
    (cut6_9_z_us r 9 0 h19)

theorem seed28534 (r : Model) : Yes (asgn r) (seeds 28534) :=
  moveClause r 28534 (sparseMask 0xc5013102d404ea06d006f9079e092109610a490ac330cf30d33121312531df31e3323932453247328d33493377337935bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7177 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 3 1 9 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_1_6_us r 3 h15)
    (cut5_9_6_us r 1 h8)
    (cut5_6_z_9s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_1_5_us r 3 h17)
    (cut3_9_5_us r 1 h12)
    (cut3_6_5_9s r h5)
    (cut1_5_z_6s r 3 h16)
    (cut1_3_z_5s r 3 h18)
    (cut1_9_z_us r 3 1 h20)
    (cut1_6_z_9s r 3 h14)
    (cut9_5_z_up r 1 6 h23)
    (cut9_3_z_up r 1 5 h22)
    (cut9_1_z_up r 1 3 h21)
    (cut9_6_z_up r 1 9 h24)
    (cut6_5_9_us r 6 h6)
    (cut6_3_9_us r 5 h9)
    (cut6_1_9_us r 3 h13)
    (cut6_9_z_us r 9 1 h19)

theorem seed28535 (r : Model) : Yes (asgn r) (seeds 28535) :=
  moveClause r 28535 (sparseMask 0xc5013106ff099109c70a4d0ac330cf30d33121312532133217323b3245324732a5334d338b338d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 5 3 1 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_1_6_us r 3 h15)
    (cut5_10_6_us r 1 h8)
    (cut5_6_z_10s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_1_5_us r 3 h17)
    (cut3_10_5_us r 1 h12)
    (cut3_6_5_10s r h5)
    (cut1_5_z_6s r 3 h16)
    (cut1_3_z_5s r 3 h18)
    (cut1_10_z_us r 3 1 h20)
    (cut1_6_z_10s r 3 h14)
    (cut10_5_z_up r 1 6)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut6_5_10_us r 6 h6)
    (cut6_3_10_us r 5 h9)
    (cut6_1_10_us r 3 h13)
    (cut6_10_z_us r 10 1 h19)

theorem seed28536 (r : Model) : Yes (asgn r) (seeds 28536) :=
  moveClause r 28536 (sparseMask 0xc5013103d104d906c106f3079108a108e30aa90ad130d130d53123312731a931ad323732453247327533453363336535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7171 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 5 3 2 8 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_2_6_us r 3 h15)
    (cut5_8_6_us r 2 h8)
    (cut5_6_z_8s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_2_5_us r 3 h17)
    (cut3_8_5_us r 2 h12)
    (cut3_6_5_8s r h5)
    (cut2_5_z_6s r 3 h16)
    (cut2_3_z_5s r 3 h18)
    (cut2_8_z_us r 3 2 h20)
    (cut2_6_z_8s r 3 h14)
    (cut8_5_z_us r 2 6 h22)
    (cut8_3_z_us r 2 5 h23)
    (cut8_2_z_us r 2 3 h24)
    (cut8_6_z_us r 2 8 h21)
    (cut6_5_8_us r 6 h6)
    (cut6_3_8_us r 5 h9)
    (cut6_2_8_us r 3 h13)
    (cut6_8_z_us r 8 2 h19)

theorem seed28537 (r : Model) : Yes (asgn r) (seeds 28537) :=
  moveClause r 28537 (sparseMask 0xc5013106ff099d09c70ab30ad130d130d53123312732153219323b3245324732a5334d338b338d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTestAdj r.q 5 3 2 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h10)
    (cut5_2_6_us r 3 h15)
    (cut5_10_6_us r 2 h8)
    (cut5_6_z_10s r 6 h7)
    (cut3_5_z_6s r 5 h11)
    (cut3_2_5_us r 3 h17)
    (cut3_10_5_us r 2 h12)
    (cut3_6_5_10s r h5)
    (cut2_5_z_6s r 3 h16)
    (cut2_3_z_5s r 3 h18)
    (cut2_10_z_us r 3 2 h20)
    (cut2_6_z_10s r 3 h14)
    (cut10_5_z_up r 2 6)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_us r 6 h6)
    (cut6_3_10_us r 5 h9)
    (cut6_2_10_us r 3 h13)
    (cut6_10_z_us r 10 2 h19)

theorem seed28538 (r : Model) : Yes (asgn r) (seeds 28538) :=
  moveClause r 28538 (sparseMask 0xc5013104c504d906af06c106f30791084b086d08ef0b03323532453247327533413363336533df33eb33ed35a535af36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7171 r) rfl
  let h7 := neg h (eq7166 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6758 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6726 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAdj r.q 5 3 7 8 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h15)
    (cut5_7_6_us r 3 h13)
    (cut5_8_6_7s r h5)
    (cut5_6_z_8s r 6 h12)
    (cut3_5_z_6s r 5 h16)
    (cut3_7_5_us r 3 h17)
    (cut3_8_5_7s r h7)
    (cut3_6_5_8s r h6)
    (cut7_5_z_us r 3 6 h22)
    (cut7_3_z_us r 3 5 h24)
    (cut7_8_z_us r 3 7 h18)
    (cut7_6_z_8s r 3 h8)
    (cut8_5_z_us r 7 6 h21)
    (cut8_3_z_us r 7 5 h23)
    (cut8_7_z_us r 7 3 h19)
    (cut8_6_z_us r 7 8 h20)
    (cut6_5_8_us r 6 h11)
    (cut6_3_8_us r 5 h14)
    (cut6_7_8_us r 3 h9)
    (cut6_8_z_7s r 8 h10)

theorem seed28539 (r : Model) : Yes (asgn r) (seeds 28539) :=
  moveClause r 28539 (sparseMask 0xc5013904c504d606be0848087908ec097909cd09d00b033235326f32713369336b339735a935cb37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 3 7 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_8_us r 5 h11)
    (cut5_7_8_us r 3 h10)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h8)
    (cut3_5_z_8s r 5 h12)
    (cut3_7_5_us r 3 h13)
    (cut3_10_5_7s r h7)
    (cut3_8_5_10s r h6)
    (cut7_5_z_8s r 3 h9)
    (cut7_3_z_us r 3 5 h15)
    (cut7_10_z_us r 3 7 h14)
    (cut7_8_z_10p r 3 h19)
    (cut10_5_z_up r 7 8)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_5_10_up r 8 h17)
    (cut8_3_10_up r 5 h16)
    (cut8_7_10_up r 3 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed28540 (r : Model) : Yes (asgn r) (seeds 28540) :=
  moveClause r 28540 (sparseMask 0xc5013104d906c106ff078e097d09d00b0b32373245324732a53345338b338d33f5340d35b535c73701) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7183 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq6727 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 3 8 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h14)
    (cut5_8_6_us r 3 h12)
    (cut5_10_6_8s r h5)
    (cut5_6_z_10s r 6 h11)
    (cut3_5_z_6s r 5 h15)
    (cut3_8_5_us r 3 h16)
    (cut3_10_5_8s r h7)
    (cut3_6_5_10s r h6)
    (cut8_5_z_us r 3 6 h17)
    (cut8_3_z_us r 3 5 h18)
    (cut8_10_z_up r 3 8 h20)
    (cut8_6_z_10p r 3 h19)
    (cut10_5_z_up r 8 6)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_6_z_up r 8 10)
    (cut6_5_10_us r 6 h10)
    (cut6_3_10_us r 5 h13)
    (cut6_8_10_us r 3 h8)
    (cut6_10_z_8s r 10 h9)

theorem seed28541 (r : Model) : Yes (asgn r) (seeds 28541) :=
  moveClause r 28541 (sparseMask 0xc5013104ea06d006ed079e07c1085609690b11323932453247325f3291334933513353337f33e333f933fb35a335bd3703) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq7165 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6864 r) rfl
  let h15 := neg h (eq6772 r) rfl
  let h16 := neg h (eq6747 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq6728 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 5 3 9 7 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_6_us r 5 h17)
    (cut5_9_6_us r 3 h14)
    (cut5_7_6_9s r h5)
    (cut5_6_z_7s r 6 h13)
    (cut3_5_z_6s r 5 h18)
    (cut3_9_5_us r 3 h19)
    (cut3_7_5_9s r h6)
    (cut3_6_5_7s r h7)
    (cut9_5_z_up r 3 6 h22)
    (cut9_3_z_up r 3 5 h21)
    (cut9_7_z_up r 3 9 h24)
    (cut9_6_z_up r 3 7 h23)
    (cut7_5_9_us r 6 h11)
    (cut7_3_9_us r 5 h15)
    (cut7_9_z_us r 9 3 h20)
    (cut7_6_9_us r 7 h8)
    (cut6_5_7_us r 6 h12)
    (cut6_3_7_us r 5 h16)
    (cut6_9_7_us r 3 h10)
    (cut6_7_z_9s r 7 h9)

theorem seed28542 (r : Model) : Yes (asgn r) (seeds 28542) :=
  moveClause r 28542 (sparseMask 0xc5014104ea06aa07c108560969097909ca0b1132393291329f32a1335f339b35a935bd38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 5 3 9 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h8)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h9)
    (cut3_5_z_10s r 5 h11)
    (cut3_9_5_us r 3 h13)
    (cut3_7_5_9s r h6)
    (cut3_10_5_7s r h7)
    (cut9_5_z_10p r 3)
    (cut9_3_z_up r 3 5 h15)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut7_5_9_10p r h16)
    (cut7_3_9_us r 5 h12)
    (cut7_9_z_us r 9 3 h14)
    (cut7_10_9_up r 7 h18)
    (cut10_5_z_up r 7 10)
    (cut10_3_z_up r 7 5)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)

theorem seed28543 (r : Model) : Yes (asgn r) (seeds 28543) :=
  moveClause r 28543 (sparseMask 0xc5013504d804ea06c006d007bb084a0856087308ee08f60968096e0b1132393259325b3279335b3369336b35b135bf37f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7172 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 3 9 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_3_7_us r 5 h12)
    (cut5_9_7_us r 3 h10)
    (cut5_8_7_9s r h5)
    (cut5_7_z_8s r 7 h9)
    (cut3_5_z_7s r 5 h13)
    (cut3_9_5_us r 3 h14)
    (cut3_8_5_9s r h6)
    (cut3_7_5_8s r h7)
    (cut9_5_z_up r 3 7 h18)
    (cut9_3_z_up r 3 5 h16)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h20)
    (cut8_5_9_up r 7 h17)
    (cut8_3_9_up r 5 h15)
    (cut8_9_z_up r 9 3 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_5_8_us r 7 h8)
    (cut7_3_8_us r 5 h11)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed28544 (r : Model) : Yes (asgn r) (seeds 28544) :=
  moveClause r 28544 (sparseMask 0xc5013504c5052706af082d09b509cd0b150b633235323b3259325b32fb32fd335f35c335c537db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6726 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAdj r.q 5 3 10 4 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_3_7_us r 5 h12)
    (cut5_10_7_us r 3 h9)
    (cut5_4_7_10s r h5)
    (cut5_7_z_us r 7 4 h18)
    (cut3_5_z_7s r 5 h13)
    (cut3_10_5_us r 3 h14)
    (cut3_4_5_10s r h8)
    (cut3_7_5_us r 4 h15)
    (cut10_5_z_up r 3 7)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut4_5_10_7s r h6)
    (cut4_3_10_5s r h7)
    (cut4_10_z_us r 10 3 h17)
    (cut4_7_10_us r 4 h11)
    (cut7_5_z_us r 4 7 h19)
    (cut7_3_z_us r 4 5 h20)
    (cut7_10_z_us r 4 3 h16)
    (cut7_4_z_10s r 4 h10)

theorem seed28545 (r : Model) : Yes (asgn r) (seeds 28545) :=
  moveClause r 28545 (sparseMask 0xc5013904d9052705d806c108d509b509d00b150b6b3237323b326f327132ff337335c335c538833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 3 10 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_3_8_us r 5 h11)
    (cut5_10_8_us r 3 h9)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)
    (cut3_5_z_8s r 5 h12)
    (cut3_10_5_us r 3 h13)
    (cut3_4_5_10s r h8)
    (cut3_8_5_us r 4 h14)
    (cut10_5_z_up r 3 8)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_5_10_8s r h6)
    (cut4_3_10_5s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_8_10_us r 4 h10)
    (cut8_5_z_us r 4 8 h17)
    (cut8_3_z_us r 4 5 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed28546 (r : Model) : Yes (asgn r) (seeds 28546) :=
  moveClause r 28546 (sparseMask 0x6900ff0131016d0201029905b1069b07030719076f09e109fd0a2b30b730b930d730db30df30e73121312532af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTestAdj r.q 5 4 0 1 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h5)
    (cut5_0_6_us r 4 h10)
    (cut5_1_6_us r 0 h8)
    (cut5_6_z_us r 6 1 h16)
    (cut4_5_z_6s r 5 h6)
    (cut4_0_5_us r 4 h14)
    (cut4_1_5_us r 0 h12)
    (cut4_6_5_us r 1 h7)
    (cut0_5_z_6s r 4 h11)
    (cut0_4_z_5s r 4 h15)
    (cut0_1_z_us r 4 0 h22)
    (cut0_6_z_us r 4 1 h18)
    (cut1_5_z_6s r 0 h9)
    (cut1_4_z_5s r 0 h13)
    (cut1_0_z_us r 0 4 h24)
    (cut1_6_z_us r 0 1 h17)
    (cut6_5_z_us r 1 6 h19)
    (cut6_4_z_us r 1 5 h20)
    (cut6_0_z_us r 1 4 h23)
    (cut6_1_z_us r 1 0 h21)

theorem seed28547 (r : Model) : Yes (asgn r) (seeds 28547) :=
  moveClause r 28547 (sparseMask 0xa300ff0131016d031503a705b1069b0703072f076f09fd0a5d0a9730b730b930d930dd30df30e73123312732af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTestAdj r.q 5 4 0 2 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h5)
    (cut5_0_6_us r 4 h10)
    (cut5_2_6_us r 0 h8)
    (cut5_6_z_us r 6 2 h16)
    (cut4_5_z_6s r 5 h6)
    (cut4_0_5_us r 4 h14)
    (cut4_2_5_us r 0 h12)
    (cut4_6_5_us r 2 h7)
    (cut0_5_z_6s r 4 h11)
    (cut0_4_z_5s r 4 h15)
    (cut0_2_z_us r 4 0 h22)
    (cut0_6_z_us r 4 2 h18)
    (cut2_5_z_6s r 0 h9)
    (cut2_4_z_5s r 0 h13)
    (cut2_0_z_us r 0 4 h24)
    (cut2_6_z_us r 0 2 h17)
    (cut6_5_z_us r 2 6 h19)
    (cut6_4_z_us r 2 5 h20)
    (cut6_0_z_us r 2 4 h23)
    (cut6_2_z_us r 2 0 h21)

theorem seed28548 (r : Model) : Yes (asgn r) (seeds 28548) :=
  moveClause r 28548 (sparseMask 0xa300ff014103150985099d09bf09fd0a5d0ab330b730b930d930dd3107310f320d321132b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTestAdj r.q 5 4 0 2 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h5)
    (cut5_0_10_us r 4 h10)
    (cut5_2_10_us r 0 h8)
    (cut5_10_z_us r 10 2 h16)
    (cut4_5_z_10s r 5 h6)
    (cut4_0_5_us r 4 h14)
    (cut4_2_5_us r 0 h12)
    (cut4_10_5_us r 2 h7)
    (cut0_5_z_10s r 4 h11)
    (cut0_4_z_5s r 4 h15)
    (cut0_2_z_us r 4 0 h19)
    (cut0_10_z_us r 4 2 h18)
    (cut2_5_z_10s r 0 h9)
    (cut2_4_z_5s r 0 h13)
    (cut2_0_z_us r 0 4 h20)
    (cut2_10_z_us r 0 2 h17)
    (cut10_5_z_up r 2 10)
    (cut10_4_z_up r 2 5)
    (cut10_0_z_up r 2 4)
    (cut10_2_z_up r 2 0)

theorem seed28549 (r : Model) : Yes (asgn r) (seeds 28549) :=
  moveClause r 28549 (sparseMask 0xdd00ff0131016d042304af05b1069b07030745076f09fd0ac10af930b730b930df30e7322f32313245324732af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 5 4 0 3 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h5)
    (cut5_0_6_us r 4 h12)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h16)
    (cut4_5_z_6s r 5 h6)
    (cut4_0_5_us r 4 h14)
    (cut4_3_5_us r 0 h10)
    (cut4_6_5_us r 3 h7)
    (cut0_5_z_6s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_3_z_us r 4 0 h22)
    (cut0_6_z_us r 4 3 h18)
    (cut3_5_z_6s r 0 h9)
    (cut3_4_z_5s r 0 h11)
    (cut3_0_z_us r 0 4 h24)
    (cut3_6_z_us r 0 3 h17)
    (cut6_5_z_us r 3 6 h19)
    (cut6_4_z_us r 3 5 h20)
    (cut6_0_z_us r 3 4 h23)
    (cut6_3_z_us r 3 0 h21)

theorem seed28550 (r : Model) : Yes (asgn r) (seeds 28550) :=
  moveClause r 28550 (sparseMask 0xff0135016d018f05b105c706af0703078107b5083d09fd0bc730b730b930e930f1312b32af32c532c733413351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAdj r.q 5 4 0 6 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_7_us r 5 h9)
    (cut5_0_7_us r 4 h13)
    (cut5_6_7_us r 0 h7)
    (cut5_7_z_6s r 7 h8)
    (cut4_5_z_7s r 5 h10)
    (cut4_0_5_us r 4 h15)
    (cut4_6_5_us r 0 h11)
    (cut4_7_5_6s r h5)
    (cut0_5_z_7s r 4 h14)
    (cut0_4_z_5s r 4 h16)
    (cut0_6_z_us r 4 0 h19)
    (cut0_7_z_6s r 4 h12)
    (cut6_5_z_7s r 0 h6)
    (cut6_4_z_us r 0 5 h22)
    (cut6_0_z_us r 0 4 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut7_5_z_us r 6 7 h20)
    (cut7_4_z_us r 6 5 h21)
    (cut7_0_z_us r 6 4 h23)
    (cut7_6_z_us r 6 0 h18)

theorem seed28551 (r : Model) : Yes (asgn r) (seeds 28551) :=
  moveClause r 28551 (sparseMask 0xff0131018f05c706af06ed078107cb083d09fd0c0b30b730b930df30e73129313132b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAdj r.q 5 4 0 7 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_7_6_us r 0 h8)
    (cut5_6_z_7s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_7_5_us r 0 h12)
    (cut4_6_5_7s r h5)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_7_z_us r 4 0 h20)
    (cut0_6_z_7s r 4 h14)
    (cut7_5_z_us r 0 6 h22)
    (cut7_4_z_us r 0 5 h23)
    (cut7_0_z_us r 0 4 h24)
    (cut7_6_z_us r 0 7 h21)
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_0_7_us r 4 h13)
    (cut6_7_z_us r 7 0 h19)

theorem seed28552 (r : Model) : Yes (asgn r) (seeds 28552) :=
  moveClause r 28552 (sparseMask 0xff0139018f01ab05c705db06c107cb084b086d08ef09fd0c0b30b730b930f330fb317332b132d332d533573369336b35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAdj r.q 5 4 0 7 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_8_us r 5 h9)
    (cut5_0_8_us r 4 h13)
    (cut5_7_8_us r 0 h7)
    (cut5_8_z_7s r 8 h8)
    (cut4_5_z_8s r 5 h10)
    (cut4_0_5_us r 4 h15)
    (cut4_7_5_us r 0 h11)
    (cut4_8_5_7s r h5)
    (cut0_5_z_8s r 4 h14)
    (cut0_4_z_5s r 4 h16)
    (cut0_7_z_us r 4 0 h19)
    (cut0_8_z_7s r 4 h12)
    (cut7_5_z_8s r 0 h6)
    (cut7_4_z_us r 0 5 h22)
    (cut7_0_z_us r 0 4 h24)
    (cut7_8_z_us r 0 7 h17)
    (cut8_5_z_us r 7 8 h20)
    (cut8_4_z_us r 7 5 h21)
    (cut8_0_z_us r 7 4 h23)
    (cut8_7_z_us r 7 0 h18)

theorem seed28553 (r : Model) : Yes (asgn r) (seeds 28553) :=
  moveClause r 28553 (sparseMask 0xff013101ab05db06c106f30791087d08e309fd0c4d30b730b930df30e73133313b32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 5 4 0 8 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_8_6_us r 0 h8)
    (cut5_6_z_8s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_8_5_us r 0 h12)
    (cut4_6_5_8s r h5)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_8_z_us r 4 0 h20)
    (cut0_6_z_8s r 4 h14)
    (cut8_5_z_us r 0 6 h22)
    (cut8_4_z_us r 0 5 h23)
    (cut8_0_z_us r 0 4 h24)
    (cut8_6_z_us r 0 8 h21)
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_0_8_us r 4 h13)
    (cut6_8_z_us r 8 0 h19)

theorem seed28554 (r : Model) : Yes (asgn r) (seeds 28554) :=
  moveClause r 28554 (sparseMask 0xff013501ab05db06c107bb084b087d08ef09fd0c4d30b730b930e930f13171317932b332c532c732dd33573369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 5 4 0 8 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h10)
    (cut5_0_7_us r 4 h15)
    (cut5_8_7_us r 0 h8)
    (cut5_7_z_8s r 7 h7)
    (cut4_5_z_7s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_8_5_us r 0 h12)
    (cut4_7_5_8s r h5)
    (cut0_5_z_7s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_8_z_us r 4 0 h20)
    (cut0_7_z_8s r 4 h14)
    (cut8_5_z_us r 0 7 h22)
    (cut8_4_z_us r 0 5 h23)
    (cut8_0_z_us r 0 4 h24)
    (cut8_7_z_us r 0 8 h21)
    (cut7_5_8_us r 7 h6)
    (cut7_4_8_us r 5 h9)
    (cut7_0_8_us r 4 h13)
    (cut7_8_z_us r 8 0 h19)

theorem seed28555 (r : Model) : Yes (asgn r) (seeds 28555) :=
  moveClause r 28555 (sparseMask 0xff014101ab05db06be087d097d09d009fd0c4d30b730b93107310f31c132b332f332f53373339735e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7198 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 0 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h8)
    (cut5_0_10_us r 4 h12)
    (cut5_8_10_us r 0 h6)
    (cut5_10_z_8s r 10 h7)
    (cut4_5_z_10s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_8_5_us r 0 h10)
    (cut4_10_5_8s r h5)
    (cut0_5_z_10s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_8_z_us r 4 0 h16)
    (cut0_10_z_8s r 4 h11)
    (cut8_5_z_10p r 0 h19)
    (cut8_4_z_us r 0 5 h17)
    (cut8_0_z_us r 0 4 h18)
    (cut8_10_z_up r 0 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_4_z_up r 8 5)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)

theorem seed28556 (r : Model) : Yes (asgn r) (seeds 28556) :=
  moveClause r 28556 (sparseMask 0xff013101c005ec06d006f9079e0913096109fd0c8d30b730b930df30e7313d314532b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 0 9 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_9_6_us r 0 h8)
    (cut5_6_z_9s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_9_5_us r 0 h12)
    (cut4_6_5_9s r h5)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_9_z_us r 4 0 h20)
    (cut0_6_z_9s r 4 h14)
    (cut9_5_z_up r 0 6 h23)
    (cut9_4_z_up r 0 5 h22)
    (cut9_0_z_up r 0 4 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut6_5_9_us r 6 h6)
    (cut6_4_9_us r 5 h9)
    (cut6_0_9_us r 4 h13)
    (cut6_9_z_us r 9 0 h19)

theorem seed28557 (r : Model) : Yes (asgn r) (seeds 28557) :=
  moveClause r 28557 (sparseMask 0xff014101c005ec0913098109fd0c8d30b730b93107310f31f532b532f332f53387339b35ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAdj r.q 5 4 0 9 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h8)
    (cut5_0_10_us r 4 h12)
    (cut5_9_10_us r 0 h6)
    (cut5_10_z_9s r 10 h7)
    (cut4_5_z_10s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_9_5_us r 0 h10)
    (cut4_10_5_9s r h5)
    (cut0_5_z_10s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_9_z_us r 4 0 h16)
    (cut0_10_z_9s r 4 h11)
    (cut9_5_z_10p r 0)
    (cut9_4_z_up r 0 5 h18)
    (cut9_0_z_up r 0 4 h17)
    (cut9_10_z_up r 0 9)
    (cut10_5_z_up r 9 10)
    (cut10_4_z_up r 9 5)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)

theorem seed28558 (r : Model) : Yes (asgn r) (seeds 28558) :=
  moveClause r 28558 (sparseMask 0xff013106ff098509c709fd0ccb30b730b930df30e73147314f32b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1220 r) rfl
  fiveTestAdj r.q 5 4 0 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_10_6_us r 0 h8)
    (cut5_6_z_10s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_10_5_us r 0 h12)
    (cut4_6_5_10s r h5)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_10_z_us r 4 0 h20)
    (cut0_6_z_10s r 4 h14)
    (cut10_5_z_up r 0 6)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)
    (cut10_6_z_up r 0 10)
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_0_10_us r 4 h13)
    (cut6_10_z_us r 10 0 h19)

theorem seed28559 (r : Model) : Yes (asgn r) (seeds 28559) :=
  moveClause r 28559 (sparseMask 0xff013901a605d806be0879098509d009fd0ccb30b730b930f330fb31bf32b732d332d53373339735f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7205 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 0 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h8)
    (cut5_0_8_us r 4 h12)
    (cut5_10_8_us r 0 h7)
    (cut5_8_z_10s r 8 h6)
    (cut4_5_z_8s r 5 h9)
    (cut4_0_5_us r 4 h14)
    (cut4_10_5_us r 0 h10)
    (cut4_8_5_10s r h5)
    (cut0_5_z_8s r 4 h13)
    (cut0_4_z_5s r 4 h15)
    (cut0_10_z_us r 4 0 h16)
    (cut0_8_z_10s r 4 h11)
    (cut10_5_z_up r 0 8)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut8_5_10_up r 8 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_0_10_up r 4 h17)
    (cut8_10_z_up r 10 0 h20)

theorem seed28560 (r : Model) : Yes (asgn r) (seeds 28560) :=
  moveClause r 28560 (sparseMask 0x6900ff0131016d0201029905b1069b07030719076f0a4f0b250bc730b730b930d730db30df30e73121312532af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTestAdj r.q 5 4 1 0 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h5)
    (cut5_1_6_us r 4 h8)
    (cut5_0_6_us r 1 h10)
    (cut5_6_z_us r 6 0 h16)
    (cut4_5_z_6s r 5 h6)
    (cut4_1_5_us r 4 h12)
    (cut4_0_5_us r 1 h14)
    (cut4_6_5_us r 0 h7)
    (cut1_5_z_6s r 4 h9)
    (cut1_4_z_5s r 4 h13)
    (cut1_0_z_us r 4 1 h24)
    (cut1_6_z_us r 4 0 h17)
    (cut0_5_z_6s r 1 h11)
    (cut0_4_z_5s r 1 h15)
    (cut0_1_z_us r 1 4 h22)
    (cut0_6_z_us r 1 0 h18)
    (cut6_5_z_us r 0 6 h19)
    (cut6_4_z_us r 0 5 h20)
    (cut6_1_z_us r 0 4 h21)
    (cut6_0_z_us r 0 1 h23)

theorem seed28561 (r : Model) : Yes (asgn r) (seeds 28561) :=
  moveClause r 28561 (sparseMask 0xff0139029902c305b105db06c107190791086908e30a2b0b2530d730db3137319f31a332af32d332d533453363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAdj r.q 5 4 1 6 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_8_us r 5 h9)
    (cut5_1_8_us r 4 h12)
    (cut5_6_8_us r 1 h7)
    (cut5_8_z_6s r 8 h8)
    (cut4_5_z_8s r 5 h10)
    (cut4_1_5_us r 4 h15)
    (cut4_6_5_us r 1 h11)
    (cut4_8_5_6s r h5)
    (cut1_5_z_8s r 4 h13)
    (cut1_4_z_5s r 4 h16)
    (cut1_6_z_us r 4 1 h19)
    (cut1_8_z_6s r 4 h14)
    (cut6_5_z_8s r 1 h6)
    (cut6_4_z_us r 1 5 h22)
    (cut6_1_z_us r 1 4 h24)
    (cut6_8_z_us r 1 6 h17)
    (cut8_5_z_us r 6 8 h20)
    (cut8_4_z_us r 6 5 h21)
    (cut8_1_z_us r 6 4 h23)
    (cut8_6_z_us r 6 1 h18)

theorem seed28562 (r : Model) : Yes (asgn r) (seeds 28562) :=
  moveClause r 28562 (sparseMask 0xff013d029902d405b105ec06d00719079e090109610a2b0b2530d730db314131d731db32af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7189 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 1 6 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h9)
    (cut5_1_9_us r 4 h12)
    (cut5_6_9_us r 1 h7)
    (cut5_9_z_6s r 9 h8)
    (cut4_5_z_9s r 5 h10)
    (cut4_1_5_us r 4 h15)
    (cut4_6_5_us r 1 h11)
    (cut4_9_5_6s r h5)
    (cut1_5_z_9s r 4 h13)
    (cut1_4_z_5s r 4 h16)
    (cut1_6_z_us r 4 1 h18)
    (cut1_9_z_6s r 4 h14)
    (cut6_5_z_9s r 1 h6)
    (cut6_4_z_us r 1 5 h19)
    (cut6_1_z_us r 1 4 h20)
    (cut6_9_z_us r 1 6 h17)
    (cut9_5_z_up r 6 9 h23)
    (cut9_4_z_up r 6 5 h22)
    (cut9_1_z_up r 6 4 h21)
    (cut9_6_z_up r 6 1 h24)

theorem seed28563 (r : Model) : Yes (asgn r) (seeds 28563) :=
  moveClause r 28563 (sparseMask 0xff013102af05c706af06ed078107df083d0a370b2530d730db312131253169316d32b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAdj r.q 5 4 1 7 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_7_6_us r 1 h8)
    (cut5_6_z_7s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_7_5_us r 1 h12)
    (cut4_6_5_7s r h5)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_7_z_us r 4 1 h20)
    (cut1_6_z_7s r 4 h14)
    (cut7_5_z_us r 1 6 h22)
    (cut7_4_z_us r 1 5 h23)
    (cut7_1_z_us r 1 4 h24)
    (cut7_6_z_us r 1 7 h21)
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_1_7_us r 4 h13)
    (cut6_7_z_us r 7 1 h19)

theorem seed28564 (r : Model) : Yes (asgn r) (seeds 28564) :=
  moveClause r 28564 (sparseMask 0xff014102c305db06be088f097d09d00a410b2530d730db31c3320b320f32b332f332f53373339735e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7198 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 1 8 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h8)
    (cut5_1_10_us r 4 h11)
    (cut5_8_10_us r 1 h6)
    (cut5_10_z_8s r 10 h7)
    (cut4_5_z_10s r 5 h9)
    (cut4_1_5_us r 4 h14)
    (cut4_8_5_us r 1 h10)
    (cut4_10_5_8s r h5)
    (cut1_5_z_10s r 4 h12)
    (cut1_4_z_5s r 4 h15)
    (cut1_8_z_us r 4 1 h16)
    (cut1_10_z_8s r 4 h13)
    (cut8_5_z_10p r 1 h19)
    (cut8_4_z_us r 1 5 h17)
    (cut8_1_z_us r 1 4 h18)
    (cut8_10_z_up r 1 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_4_z_up r 8 5)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)

theorem seed28565 (r : Model) : Yes (asgn r) (seeds 28565) :=
  moveClause r 28565 (sparseMask 0xff013106ff099109c70a4d0b2530d730db312131253213321732b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 5 4 1 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_10_6_us r 1 h8)
    (cut5_6_z_10s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_10_5_us r 1 h12)
    (cut4_6_5_10s r h5)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_10_z_us r 4 1 h20)
    (cut1_6_z_10s r 4 h14)
    (cut10_5_z_up r 1 6)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)
    (cut10_6_z_up r 1 10)
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_1_10_us r 4 h13)
    (cut6_10_z_us r 10 1 h19)

theorem seed28566 (r : Model) : Yes (asgn r) (seeds 28566) :=
  moveClause r 28566 (sparseMask 0xff013d090f09910a4d0b2530d730db31d731db322732b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6553 r) rfl
  let h15 := neg h (eq6551 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 5 4 1 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h8)
    (cut5_1_9_us r 4 h12)
    (cut5_10_9_us r 1 h7)
    (cut5_9_z_10s r 9 h6)
    (cut4_5_z_9s r 5 h9)
    (cut4_1_5_us r 4 h14)
    (cut4_10_5_us r 1 h10)
    (cut4_9_5_10s r h5)
    (cut1_5_z_9s r 4 h13)
    (cut1_4_z_5s r 4 h15)
    (cut1_10_z_us r 4 1 h16)
    (cut1_9_z_10s r 4 h11)
    (cut10_5_z_up r 1 9)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)

theorem seed28567 (r : Model) : Yes (asgn r) (seeds 28567) :=
  moveClause r 28567 (sparseMask 0xff013d03a703e205b105ec06d0072f079e090109610a970b3330d930dd314331d931dd32af32e332e533493377337935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7189 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6554 r) rfl
  let h16 := neg h (eq6552 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 2 6 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h9)
    (cut5_2_9_us r 4 h12)
    (cut5_6_9_us r 2 h7)
    (cut5_9_z_6s r 9 h8)
    (cut4_5_z_9s r 5 h10)
    (cut4_2_5_us r 4 h15)
    (cut4_6_5_us r 2 h11)
    (cut4_9_5_6s r h5)
    (cut2_5_z_9s r 4 h13)
    (cut2_4_z_5s r 4 h16)
    (cut2_6_z_us r 4 2 h18)
    (cut2_9_z_6s r 4 h14)
    (cut6_5_z_9s r 2 h6)
    (cut6_4_z_us r 2 5 h19)
    (cut6_2_z_us r 2 4 h20)
    (cut6_9_z_us r 2 6 h17)
    (cut9_5_z_up r 6 9 h23)
    (cut9_4_z_up r 6 5 h22)
    (cut9_2_z_up r 6 4 h21)
    (cut9_6_z_up r 6 2 h24)

theorem seed28568 (r : Model) : Yes (asgn r) (seeds 28568) :=
  moveClause r 28568 (sparseMask 0xff013103bd05c706af06ed078107f3083d0aa10b3330d930dd31233127316b316f32b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAdj r.q 5 4 2 7 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_7_6_us r 2 h8)
    (cut5_6_z_7s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_7_5_us r 2 h12)
    (cut4_6_5_7s r h5)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_7_z_us r 4 2 h20)
    (cut2_6_z_7s r 4 h14)
    (cut7_5_z_us r 2 6 h22)
    (cut7_4_z_us r 2 5 h23)
    (cut7_2_z_us r 2 4 h24)
    (cut7_6_z_us r 2 7 h21)
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_2_7_us r 4 h13)
    (cut6_7_z_us r 7 2 h19)

theorem seed28569 (r : Model) : Yes (asgn r) (seeds 28569) :=
  moveClause r 28569 (sparseMask 0xff013903bd03d105c705db06c107f3084b086d08ef0aa10b3330d930dd317731a131a532b132d332d533573369336b35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6554 r) rfl
  let h16 := neg h (eq6552 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAdj r.q 5 4 2 7 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_8_us r 5 h9)
    (cut5_2_8_us r 4 h12)
    (cut5_7_8_us r 2 h7)
    (cut5_8_z_7s r 8 h8)
    (cut4_5_z_8s r 5 h10)
    (cut4_2_5_us r 4 h15)
    (cut4_7_5_us r 2 h11)
    (cut4_8_5_7s r h5)
    (cut2_5_z_8s r 4 h13)
    (cut2_4_z_5s r 4 h16)
    (cut2_7_z_us r 4 2 h19)
    (cut2_8_z_7s r 4 h14)
    (cut7_5_z_8s r 2 h6)
    (cut7_4_z_us r 2 5 h22)
    (cut7_2_z_us r 2 4 h24)
    (cut7_8_z_us r 2 7 h17)
    (cut8_5_z_us r 7 8 h20)
    (cut8_4_z_us r 7 5 h21)
    (cut8_2_z_us r 7 4 h23)
    (cut8_7_z_us r 7 2 h18)

theorem seed28570 (r : Model) : Yes (asgn r) (seeds 28570) :=
  moveClause r 28570 (sparseMask 0xff013103d105db06c106f3079108a108e30aa90b3330d930dd3123312731a931ad32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 5 4 2 8 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_8_6_us r 2 h8)
    (cut5_6_z_8s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_8_5_us r 2 h12)
    (cut4_6_5_8s r h5)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_8_z_us r 4 2 h20)
    (cut2_6_z_8s r 4 h14)
    (cut8_5_z_us r 2 6 h22)
    (cut8_4_z_us r 2 5 h23)
    (cut8_2_z_us r 2 4 h24)
    (cut8_6_z_us r 2 8 h21)
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_2_8_us r 4 h13)
    (cut6_8_z_us r 8 2 h19)

theorem seed28571 (r : Model) : Yes (asgn r) (seeds 28571) :=
  moveClause r 28571 (sparseMask 0xff013103e205ec06d006f9079e092f09610aaf0b3330d930dd3123312731e131e532b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 2 9 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_9_6_us r 2 h8)
    (cut5_6_z_9s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_9_5_us r 2 h12)
    (cut4_6_5_9s r h5)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_9_z_us r 4 2 h20)
    (cut2_6_z_9s r 4 h14)
    (cut9_5_z_up r 2 6 h23)
    (cut9_4_z_up r 2 5 h22)
    (cut9_2_z_up r 2 4 h21)
    (cut9_6_z_up r 2 9 h24)
    (cut6_5_9_us r 6 h6)
    (cut6_4_9_us r 5 h9)
    (cut6_2_9_us r 4 h13)
    (cut6_9_z_us r 9 2 h19)

theorem seed28572 (r : Model) : Yes (asgn r) (seeds 28572) :=
  moveClause r 28572 (sparseMask 0xff013903d003e205da05ec06c006d0087308f6092f096e0aaf0b3330d930dd31a131a531f132b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 2 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h8)
    (cut5_2_8_us r 4 h12)
    (cut5_9_8_us r 2 h7)
    (cut5_8_z_9s r 8 h6)
    (cut4_5_z_8s r 5 h9)
    (cut4_2_5_us r 4 h14)
    (cut4_9_5_us r 2 h10)
    (cut4_8_5_9s r h5)
    (cut2_5_z_8s r 4 h13)
    (cut2_4_z_5s r 4 h15)
    (cut2_9_z_us r 4 2 h16)
    (cut2_8_z_9s r 4 h11)
    (cut9_5_z_up r 2 8 h22)
    (cut9_4_z_up r 2 5 h20)
    (cut9_2_z_up r 2 4 h18)
    (cut9_8_z_up r 2 9 h23)
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_2_9_up r 4 h17)
    (cut8_9_z_up r 9 2 h24)

theorem seed28573 (r : Model) : Yes (asgn r) (seeds 28573) :=
  moveClause r 28573 (sparseMask 0xff014103e205ec092f09810aaf0b3330d930dd31f9320d321132b532f332f53387339b35ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAdj r.q 5 4 2 9 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h8)
    (cut5_2_10_us r 4 h11)
    (cut5_9_10_us r 2 h6)
    (cut5_10_z_9s r 10 h7)
    (cut4_5_z_10s r 5 h9)
    (cut4_2_5_us r 4 h14)
    (cut4_9_5_us r 2 h10)
    (cut4_10_5_9s r h5)
    (cut2_5_z_10s r 4 h12)
    (cut2_4_z_5s r 4 h15)
    (cut2_9_z_us r 4 2 h16)
    (cut2_10_z_9s r 4 h13)
    (cut9_5_z_10p r 2)
    (cut9_4_z_up r 2 5 h18)
    (cut9_2_z_up r 2 4 h17)
    (cut9_10_z_up r 2 9)
    (cut10_5_z_up r 9 10)
    (cut10_4_z_up r 9 5)
    (cut10_2_z_up r 9 4)
    (cut10_9_z_up r 9 2)

theorem seed28574 (r : Model) : Yes (asgn r) (seeds 28574) :=
  moveClause r 28574 (sparseMask 0xff013106ff099d09c70ab30b3330d930dd312331273215321932b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTestAdj r.q 5 4 2 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_10_6_us r 2 h8)
    (cut5_6_z_10s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_10_5_us r 2 h12)
    (cut4_6_5_10s r h5)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_10_z_us r 4 2 h20)
    (cut2_6_z_10s r 4 h14)
    (cut10_5_z_up r 2 6)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_2_10_us r 4 h13)
    (cut6_10_z_us r 10 2 h19)

theorem seed28575 (r : Model) : Yes (asgn r) (seeds 28575) :=
  moveClause r 28575 (sparseMask 0xff013507c7099d09cd0ab30b3330d930dd31633167321d322132b732c532c732fd335f3391339335f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTestAdj r.q 5 4 2 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h10)
    (cut5_2_7_us r 4 h15)
    (cut5_10_7_us r 2 h8)
    (cut5_7_z_10s r 7 h7)
    (cut4_5_z_7s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_10_5_us r 2 h12)
    (cut4_7_5_10s r h5)
    (cut2_5_z_7s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_10_z_us r 4 2 h20)
    (cut2_7_z_10s r 4 h14)
    (cut10_5_z_up r 2 7)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut7_5_10_us r 7 h6)
    (cut7_4_10_us r 5 h9)
    (cut7_2_10_us r 4 h13)
    (cut7_10_z_us r 10 2 h19)

theorem seed28576 (r : Model) : Yes (asgn r) (seeds 28576) :=
  moveClause r 28576 (sparseMask 0xff013d090f099d0ab30b3330d930dd31d931dd322932b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6554 r) rfl
  let h15 := neg h (eq6552 r) rfl
  let h16 := neg h (eq1232 r) rfl
  fiveTestAdj r.q 5 4 2 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h8)
    (cut5_2_9_us r 4 h12)
    (cut5_10_9_us r 2 h7)
    (cut5_9_z_10s r 9 h6)
    (cut4_5_z_9s r 5 h9)
    (cut4_2_5_us r 4 h14)
    (cut4_10_5_us r 2 h10)
    (cut4_9_5_10s r h5)
    (cut2_5_z_9s r 4 h13)
    (cut2_4_z_5s r 4 h15)
    (cut2_10_z_us r 4 2 h16)
    (cut2_9_z_10s r 4 h11)
    (cut10_5_z_up r 2 9)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)

theorem seed28577 (r : Model) : Yes (asgn r) (seeds 28577) :=
  moveClause r 28577 (sparseMask 0xff013104d905db06c106f3079108b308e30b0b0b41322f3231324532473273327532b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6757 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAdj r.q 5 4 3 8 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_3_6_us r 4 h15)
    (cut5_8_6_us r 3 h8)
    (cut5_6_z_8s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_8_5_us r 3 h12)
    (cut4_6_5_8s r h5)
    (cut3_5_z_6s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_8_z_us r 4 3 h20)
    (cut3_6_z_8s r 4 h14)
    (cut8_5_z_us r 3 6 h22)
    (cut8_4_z_us r 3 5 h23)
    (cut8_3_z_us r 3 4 h24)
    (cut8_6_z_us r 3 8 h21)
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_3_8_us r 4 h13)
    (cut6_8_z_us r 8 3 h19)

theorem seed28578 (r : Model) : Yes (asgn r) (seeds 28578) :=
  moveClause r 28578 (sparseMask 0xff013904d804ea05da05ec06c006d0087308f6093d096e0b110b41322f3231326f3271329332b532d332d5336f338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 3 9 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h8)
    (cut5_3_8_us r 4 h12)
    (cut5_9_8_us r 3 h7)
    (cut5_8_z_9s r 8 h6)
    (cut4_5_z_8s r 5 h9)
    (cut4_3_5_us r 4 h14)
    (cut4_9_5_us r 3 h10)
    (cut4_8_5_9s r h5)
    (cut3_5_z_8s r 4 h13)
    (cut3_4_z_5s r 4 h15)
    (cut3_9_z_us r 4 3 h16)
    (cut3_8_z_9s r 4 h11)
    (cut9_5_z_up r 3 8 h22)
    (cut9_4_z_up r 3 5 h20)
    (cut9_3_z_up r 3 4 h18)
    (cut9_8_z_up r 3 9 h23)
    (cut8_5_9_up r 8 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_3_9_up r 4 h17)
    (cut8_9_z_up r 9 3 h24)

theorem seed28579 (r : Model) : Yes (asgn r) (seeds 28579) :=
  moveClause r 28579 (sparseMask 0xff013106ff09a909c70b150b41322f32313245324732a332a532b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAdj r.q 5 4 3 10 6 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_3_6_us r 4 h15)
    (cut5_10_6_us r 3 h8)
    (cut5_6_z_10s r 6 h7)
    (cut4_5_z_6s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h12)
    (cut4_6_5_10s r h5)
    (cut3_5_z_6s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h20)
    (cut3_6_z_10s r 4 h14)
    (cut10_5_z_up r 3 6)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_3_10_us r 4 h13)
    (cut6_10_z_us r 10 3 h19)

theorem seed28580 (r : Model) : Yes (asgn r) (seeds 28580) :=
  moveClause r 28580 (sparseMask 0xff013507c709a909cd0b150b41322f32313259325b32a732a932b732c532c732fd335f3391339335f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6784 r) rfl
  let h14 := neg h (eq6783 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAdj r.q 5 4 3 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h10)
    (cut5_3_7_us r 4 h15)
    (cut5_10_7_us r 3 h8)
    (cut5_7_z_10s r 7 h7)
    (cut4_5_z_7s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_10_5_us r 3 h12)
    (cut4_7_5_10s r h5)
    (cut3_5_z_7s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_10_z_us r 4 3 h20)
    (cut3_7_z_10s r 4 h14)
    (cut10_5_z_up r 3 7)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut7_5_10_us r 7 h6)
    (cut7_4_10_us r 5 h9)
    (cut7_3_10_us r 4 h13)
    (cut7_10_z_us r 10 3 h19)

theorem seed28581 (r : Model) : Yes (asgn r) (seeds 28581) :=
  moveClause r 28581 (sparseMask 0xff013d090f09a90b150b41322f32313287328932ad32b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7206 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6724 r) rfl
  let h15 := neg h (eq6723 r) rfl
  let h16 := neg h (eq1238 r) rfl
  fiveTestAdj r.q 5 4 3 10 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h8)
    (cut5_3_9_us r 4 h12)
    (cut5_10_9_us r 3 h7)
    (cut5_9_z_10s r 9 h6)
    (cut4_5_z_9s r 5 h9)
    (cut4_3_5_us r 4 h14)
    (cut4_10_5_us r 3 h10)
    (cut4_9_5_10s r h5)
    (cut3_5_z_9s r 4 h13)
    (cut3_4_z_5s r 4 h15)
    (cut3_10_z_us r 4 3 h16)
    (cut3_9_z_10s r 4 h11)
    (cut10_5_z_up r 3 9)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)

theorem seed28582 (r : Model) : Yes (asgn r) (seeds 28582) :=
  moveClause r 28582 (sparseMask 0xff013505b105db06c1079107bb084b086908e308ef0b5932af32c532c732dd335133533369336b33eb33ed35d135e136f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7188 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6810 r) rfl
  let h15 := neg h (eq6799 r) rfl
  let h16 := neg h (eq6798 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq730 r) rfl
  fiveTestAdj r.q 5 4 6 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_8_7_6s r h5)
    (cut5_7_z_8s r 7 h11)
    (cut4_5_z_7s r 5 h16)
    (cut4_6_5_us r 4 h17)
    (cut4_8_5_6s r h7)
    (cut4_7_5_8s r h6)
    (cut6_5_z_7s r 4 h12)
    (cut6_4_z_us r 4 5 h24)
    (cut6_8_z_us r 4 6 h19)
    (cut6_7_z_8s r 4 h9)
    (cut8_5_z_us r 6 7 h22)
    (cut8_4_z_us r 6 5 h23)
    (cut8_6_z_us r 6 4 h21)
    (cut8_7_z_us r 6 8 h20)
    (cut7_5_8_us r 7 h10)
    (cut7_4_8_us r 5 h14)
    (cut7_6_8_us r 4 h8)
    (cut7_8_z_us r 8 6 h18)

theorem seed28583 (r : Model) : Yes (asgn r) (seeds 28583) :=
  moveClause r 28583 (sparseMask 0xff013d05b105db05ec06c006d00791079e086908e308f60909096e0b5932af32e332e5336f3377337933f135d135e33705) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7197 r) rfl
  let h7 := neg h (eq7188 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 6 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h12)
    (cut5_6_9_us r 4 h10)
    (cut5_8_9_6s r h5)
    (cut5_9_z_8s r 9 h11)
    (cut4_5_z_9s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_8_5_6s r h7)
    (cut4_9_5_8s r h6)
    (cut6_5_z_9s r 4 h9)
    (cut6_4_z_us r 4 5 h18)
    (cut6_8_z_us r 4 6 h15)
    (cut6_9_z_8s r 4 h8)
    (cut8_5_z_9p r 6 h20)
    (cut8_4_z_us r 6 5 h17)
    (cut8_6_z_us r 6 4 h16)
    (cut8_9_z_up r 6 8 h24)
    (cut9_5_z_up r 8 9 h21)
    (cut9_4_z_up r 8 5 h19)
    (cut9_6_z_up r 8 4 h22)
    (cut9_8_z_up r 8 6 h23)

theorem seed28584 (r : Model) : Yes (asgn r) (seeds 28584) :=
  moveClause r 28584 (sparseMask 0xff013905b105da05ec06c006d00790079e087308f609010961096e0b5932af32d332d533633365338333ff35d335eb36ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7339 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7189 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6806 r) rfl
  let h13 := neg h (eq6805 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 6 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h12)
    (cut5_6_8_us r 4 h11)
    (cut5_9_8_6s r h5)
    (cut5_8_z_9s r 8 h9)
    (cut4_5_z_8s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_9_5_6s r h7)
    (cut4_8_5_9s r h6)
    (cut6_5_z_8s r 4 h10)
    (cut6_4_z_us r 4 5 h16)
    (cut6_9_z_us r 4 6 h15)
    (cut6_8_z_9s r 4 h8)
    (cut9_5_z_up r 6 8 h20)
    (cut9_4_z_up r 6 5 h18)
    (cut9_6_z_up r 6 4 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut8_5_9_up r 8 h19)
    (cut8_4_9_up r 5 h17)
    (cut8_6_9_up r 4 h21)
    (cut8_9_z_up r 9 6 h24)

theorem seed28585 (r : Model) : Yes (asgn r) (seeds 28585) :=
  moveClause r 28585 (sparseMask 0xff014105b105ec079e0901096109810b5932af32f332f53387338b338d340335d335ed370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7202 r) rfl
  let h7 := neg h (eq7189 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6822 r) rfl
  let h13 := neg h (eq6821 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 6 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h12)
    (cut5_6_10_us r 4 h10)
    (cut5_9_10_6s r h5)
    (cut5_10_z_9s r 10 h11)
    (cut4_5_z_10s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_9_5_6s r h7)
    (cut4_10_5_9s r h6)
    (cut6_5_z_10s r 4 h9)
    (cut6_4_z_us r 4 5 h16)
    (cut6_9_z_us r 4 6 h15)
    (cut6_10_z_9s r 4 h8)
    (cut9_5_z_10p r 6)
    (cut9_4_z_up r 6 5 h17)
    (cut9_6_z_up r 6 4 h18)
    (cut9_10_z_up r 6 9)
    (cut10_5_z_up r 9 10)
    (cut10_4_z_up r 9 5)
    (cut10_6_z_up r 9 4)
    (cut10_9_z_up r 9 6)

theorem seed28586 (r : Model) : Yes (asgn r) (seeds 28586) :=
  moveClause r 28586 (sparseMask 0xff013505b107c7097509c709cd0b5932af32c532c732fd33513353339133933407340935d535f136fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6826 r) rfl
  let h15 := neg h (eq6799 r) rfl
  let h16 := neg h (eq6798 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAdj r.q 5 4 6 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h15)
    (cut5_6_7_us r 4 h13)
    (cut5_10_7_6s r h5)
    (cut5_7_z_10s r 7 h11)
    (cut4_5_z_7s r 5 h16)
    (cut4_6_5_us r 4 h17)
    (cut4_10_5_6s r h7)
    (cut4_7_5_10s r h6)
    (cut6_5_z_7s r 4 h12)
    (cut6_4_z_us r 4 5 h20)
    (cut6_10_z_us r 4 6 h19)
    (cut6_7_z_10s r 4 h9)
    (cut10_5_z_up r 6 7)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut7_5_10_us r 7 h10)
    (cut7_4_10_us r 5 h14)
    (cut7_6_10_us r 4 h8)
    (cut7_10_z_us r 10 6 h18)

theorem seed28587 (r : Model) : Yes (asgn r) (seeds 28587) :=
  moveClause r 28587 (sparseMask 0xff013905b105d806be078e0879097509c709d00b5932af32d332d5336333653397340d35d535f33701) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6806 r) rfl
  let h13 := neg h (eq6805 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 6 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h12)
    (cut5_6_8_us r 4 h11)
    (cut5_10_8_6s r h5)
    (cut5_8_z_10s r 8 h9)
    (cut4_5_z_8s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_10_5_6s r h7)
    (cut4_8_5_10s r h6)
    (cut6_5_z_8s r 4 h10)
    (cut6_4_z_us r 4 5 h16)
    (cut6_10_z_us r 4 6 h15)
    (cut6_8_z_10s r 4 h8)
    (cut10_5_z_up r 6 8)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)
    (cut10_8_z_up r 6 10)
    (cut8_5_10_up r 8 h18)
    (cut8_4_10_up r 5 h17)
    (cut8_6_10_up r 4 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed28588 (r : Model) : Yes (asgn r) (seeds 28588) :=
  moveClause r 28588 (sparseMask 0xff013d05b1090f097509c70b5932af32e332e533773379339b341135d535f53707) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7190 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAdj r.q 5 4 6 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h12)
    (cut5_6_9_us r 4 h11)
    (cut5_10_9_6s r h5)
    (cut5_9_z_10s r 9 h9)
    (cut4_5_z_9s r 5 h13)
    (cut4_6_5_us r 4 h14)
    (cut4_10_5_6s r h7)
    (cut4_9_5_10s r h6)
    (cut6_5_z_9s r 4 h10)
    (cut6_4_z_us r 4 5 h16)
    (cut6_10_z_us r 4 6 h15)
    (cut6_9_z_10s r 4 h8)
    (cut10_5_z_up r 6 9)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)
    (cut10_9_z_up r 6 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)

theorem seed28589 (r : Model) : Yes (asgn r) (seeds 28589) :=
  moveClause r 28589 (sparseMask 0x4700ff0131018f05b105c7069b06af076f078107cb083d0b630bc73129313132af32b132b932bb332f3331334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6852 r) rfl
  let h9 := neg h (eq6851 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAdj r.q 5 4 7 0 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_7_6_us r 4 h7)
    (cut5_0_6_7s r h5)
    (cut5_6_z_us r 6 0 h19)
    (cut4_5_z_6s r 5 h11)
    (cut4_7_5_us r 4 h12)
    (cut4_0_5_7s r h8)
    (cut4_6_5_us r 0 h13)
    (cut7_5_z_us r 4 6 h20)
    (cut7_4_z_us r 4 5 h22)
    (cut7_0_z_us r 4 7 h24)
    (cut7_6_z_us r 4 0 h18)
    (cut0_5_7_6s r h6)
    (cut0_4_7_5s r h9)
    (cut0_7_z_us r 7 4 h17)
    (cut0_6_7_us r 0 h15)
    (cut6_5_z_us r 0 6 h21)
    (cut6_4_z_us r 0 5 h23)
    (cut6_7_z_us r 0 4 h16)
    (cut6_0_z_7s r 0 h14)

theorem seed28590 (r : Model) : Yes (asgn r) (seeds 28590) :=
  moveClause r 28590 (sparseMask 0x4700ff0141018f05c707cb09bf09cd0b630ccb318732b132b732f332f5332f333133913393343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6852 r) rfl
  let h10 := neg h (eq6851 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAdj r.q 5 4 7 0 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h8)
    (cut5_0_10_7s r h5)
    (cut5_10_z_us r 10 0 h17)
    (cut4_5_z_10s r 5 h12)
    (cut4_7_5_us r 4 h14)
    (cut4_0_5_7s r h9)
    (cut4_10_5_us r 0 h13)
    (cut7_5_z_10s r 4 h7)
    (cut7_4_z_us r 4 5 h19)
    (cut7_0_z_us r 4 7 h20)
    (cut7_10_z_us r 4 0 h16)
    (cut0_5_7_10s r h6)
    (cut0_4_7_5s r h10)
    (cut0_7_z_us r 7 4 h18)
    (cut0_10_7_us r 0 h15)
    (cut10_5_z_up r 0 10)
    (cut10_4_z_up r 0 5)
    (cut10_7_z_up r 0 4)
    (cut10_0_z_up r 0 7)

theorem seed28591 (r : Model) : Yes (asgn r) (seeds 28591) :=
  moveClause r 28591 (sparseMask 0xff013905c705db06c106ed07810791083d084b086908ef0b6332b132cb32d332d533453369336b33df35d135d737e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq7188 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6806 r) rfl
  let h14 := neg h (eq6805 r) rfl
  let h15 := neg h (eq6801 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq741 r) rfl
  fiveTestAdj r.q 5 4 7 6 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_8_us r 5 h13)
    (cut5_7_8_us r 4 h11)
    (cut5_6_8_7s r h6)
    (cut5_8_z_6s r 8 h12)
    (cut4_5_z_8s r 5 h14)
    (cut4_7_5_us r 4 h16)
    (cut4_6_5_7s r h7)
    (cut4_8_5_6s r h8)
    (cut7_5_z_8s r 4 h10)
    (cut7_4_z_us r 4 5 h24)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h17)
    (cut6_5_7_8s r h5)
    (cut6_4_7_us r 5 h15)
    (cut6_7_z_us r 7 4 h19)
    (cut6_8_7_us r 6 h9)
    (cut8_5_z_us r 6 8 h22)
    (cut8_4_z_us r 6 5 h23)
    (cut8_7_z_us r 6 4 h18)
    (cut8_6_z_us r 6 7 h20)

theorem seed28592 (r : Model) : Yes (asgn r) (seeds 28592) :=
  moveClause r 28592 (sparseMask 0xff013d05c705db05ec06c006d0084b0856086d08ef08f609090968096e0b6332b132e332e5336f337d337f35d935e337f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7197 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 7 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h9)
    (cut5_8_9_7s r h5)
    (cut5_9_z_8s r 9 h10)
    (cut4_5_z_9s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_8_5_7s r h7)
    (cut4_9_5_8s r h6)
    (cut7_5_z_9s r 4 h8)
    (cut7_4_z_us r 4 5 h17)
    (cut7_8_z_us r 4 7 h14)
    (cut7_9_z_8p r 4 h23)
    (cut8_5_z_9p r 7 h19)
    (cut8_4_z_us r 7 5 h16)
    (cut8_7_z_us r 7 4 h15)
    (cut8_9_z_up r 7 8 h24)
    (cut9_5_z_up r 8 9 h20)
    (cut9_4_z_up r 8 5 h18)
    (cut9_7_z_up r 8 4 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed28593 (r : Model) : Yes (asgn r) (seeds 28593) :=
  moveClause r 28593 (sparseMask 0xff014105c705db06be084b086d08ef097d09cc09d00b6332b132f332f533733391339335d935e537fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7198 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 7 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h9)
    (cut5_8_10_7s r h5)
    (cut5_10_z_8s r 10 h10)
    (cut4_5_z_10s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_8_5_7s r h7)
    (cut4_10_5_8s r h6)
    (cut7_5_z_10s r 4 h8)
    (cut7_4_z_us r 4 5 h17)
    (cut7_8_z_us r 4 7 h14)
    (cut7_10_z_8p r 4 h19)
    (cut8_5_z_10p r 7 h18)
    (cut8_4_z_us r 7 5 h16)
    (cut8_7_z_us r 7 4 h15)
    (cut8_10_z_up r 7 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_4_z_up r 8 5)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed28594 (r : Model) : Yes (asgn r) (seeds 28594) :=
  moveClause r 28594 (sparseMask 0xff013105c705ec06af06d006f9079e0856090509690b6332b132b932bb32e933413377337933e333f933fb35db35e736f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7199 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6816 r) rfl
  let h15 := neg h (eq6793 r) rfl
  let h16 := neg h (eq6792 r) rfl
  let h17 := neg h (eq6788 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 5 4 7 9 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h15)
    (cut5_7_6_us r 4 h13)
    (cut5_9_6_7s r h5)
    (cut5_6_z_9s r 6 h12)
    (cut4_5_z_6s r 5 h16)
    (cut4_7_5_us r 4 h17)
    (cut4_9_5_7s r h7)
    (cut4_6_5_9s r h6)
    (cut7_5_z_us r 4 6 h19)
    (cut7_4_z_us r 4 5 h20)
    (cut7_9_z_us r 4 7 h18)
    (cut7_6_z_9s r 4 h8)
    (cut9_5_z_up r 7 6 h22)
    (cut9_4_z_up r 7 5 h21)
    (cut9_7_z_up r 7 4 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_5_9_us r 6 h11)
    (cut6_4_9_us r 5 h14)
    (cut6_7_9_us r 4 h9)
    (cut6_9_z_7s r 9 h10)

theorem seed28595 (r : Model) : Yes (asgn r) (seeds 28595) :=
  moveClause r 28595 (sparseMask 0xff013905c705da05ec06c006d0084a0856087308ee08f609050969096e0b6332b132d332d53369336b338335db35eb37eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 7 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h10)
    (cut5_9_8_7s r h5)
    (cut5_8_z_9s r 8 h8)
    (cut4_5_z_8s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_9_5_7s r h7)
    (cut4_8_5_9s r h6)
    (cut7_5_z_8s r 4 h9)
    (cut7_4_z_us r 4 5 h15)
    (cut7_9_z_us r 4 7 h14)
    (cut7_8_z_9p r 4 h22)
    (cut9_5_z_up r 7 8 h19)
    (cut9_4_z_up r 7 5 h17)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_5_9_up r 8 h18)
    (cut8_4_9_up r 5 h16)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed28596 (r : Model) : Yes (asgn r) (seeds 28596) :=
  moveClause r 28596 (sparseMask 0xff014105c705ec085609050969098109ca0b6332b132f332f533873391339335db35ed37fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7202 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 5 4 7 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h9)
    (cut5_9_10_7s r h5)
    (cut5_10_z_9s r 10 h10)
    (cut4_5_z_10s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_9_5_7s r h7)
    (cut4_10_5_9s r h6)
    (cut7_5_z_10s r 4 h8)
    (cut7_4_z_us r 4 5 h15)
    (cut7_9_z_us r 4 7 h14)
    (cut7_10_z_9p r 4 h18)
    (cut9_5_z_10p r 7)
    (cut9_4_z_up r 7 5 h16)
    (cut9_7_z_up r 7 4 h17)
    (cut9_10_z_up r 7 9)
    (cut10_5_z_up r 9 10)
    (cut10_4_z_up r 9 5)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed28597 (r : Model) : Yes (asgn r) (seeds 28597) :=
  moveClause r 28597 (sparseMask 0xff013105c706af06ff097909cd0b6332b132b932bb32f93341338b338d33e73407340935dd35ef36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6824 r) rfl
  let h15 := neg h (eq6793 r) rfl
  let h16 := neg h (eq6792 r) rfl
  let h17 := neg h (eq6788 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAdj r.q 5 4 7 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h15)
    (cut5_7_6_us r 4 h13)
    (cut5_10_6_7s r h5)
    (cut5_6_z_10s r 6 h12)
    (cut4_5_z_6s r 5 h16)
    (cut4_7_5_us r 4 h17)
    (cut4_10_5_7s r h7)
    (cut4_6_5_10s r h6)
    (cut7_5_z_us r 4 6 h19)
    (cut7_4_z_us r 4 5 h20)
    (cut7_10_z_us r 4 7 h18)
    (cut7_6_z_10s r 4 h8)
    (cut10_5_z_up r 7 6)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_5_10_us r 6 h11)
    (cut6_4_10_us r 5 h14)
    (cut6_7_10_us r 4 h9)
    (cut6_10_z_7s r 10 h10)

theorem seed28598 (r : Model) : Yes (asgn r) (seeds 28598) :=
  moveClause r 28598 (sparseMask 0xff013905c705d806be0848087908ec097909cd09d00b6332b132d332d53369336b339735dd35f337ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 7 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h11)
    (cut5_7_8_us r 4 h10)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h8)
    (cut4_5_z_8s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_10_5_7s r h7)
    (cut4_8_5_10s r h6)
    (cut7_5_z_8s r 4 h9)
    (cut7_4_z_us r 4 5 h15)
    (cut7_10_z_us r 4 7 h14)
    (cut7_8_z_10p r 4 h19)
    (cut10_5_z_up r 7 8)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_5_10_up r 8 h17)
    (cut8_4_10_up r 5 h16)
    (cut8_7_10_up r 4 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed28599 (r : Model) : Yes (asgn r) (seeds 28599) :=
  moveClause r 28599 (sparseMask 0xff013d05c7090f0966097909cd0b6332b132e332e5337d337f339b35dd35f537f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 5 4 7 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h11)
    (cut5_7_9_us r 4 h10)
    (cut5_10_9_7s r h5)
    (cut5_9_z_10s r 9 h8)
    (cut4_5_z_9s r 5 h12)
    (cut4_7_5_us r 4 h13)
    (cut4_10_5_7s r h7)
    (cut4_9_5_10s r h6)
    (cut7_5_z_9s r 4 h9)
    (cut7_4_z_us r 4 5 h15)
    (cut7_10_z_us r 4 7 h14)
    (cut7_9_z_10p r 4 h16)
    (cut10_5_z_up r 7 9)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed28600 (r : Model) : Yes (asgn r) (seeds 28600) :=
  moveClause r 28600 (sparseMask 0x5100ff013101ab05b105db069b06c1076f0791087d08e30b6b0bc73133313b32af32b332b932bb33333335334533d133d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq6933 r) rfl
  let h6 := neg h (eq6932 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6854 r) rfl
  let h9 := neg h (eq6853 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6601 r) rfl
  let h15 := neg h (eq6597 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 5 4 8 0 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_8_6_us r 4 h7)
    (cut5_0_6_8s r h5)
    (cut5_6_z_us r 6 0 h19)
    (cut4_5_z_6s r 5 h11)
    (cut4_8_5_us r 4 h12)
    (cut4_0_5_8s r h8)
    (cut4_6_5_us r 0 h13)
    (cut8_5_z_us r 4 6 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_0_z_us r 4 8 h24)
    (cut8_6_z_us r 4 0 h18)
    (cut0_5_8_6s r h6)
    (cut0_4_8_5s r h9)
    (cut0_8_z_us r 8 4 h17)
    (cut0_6_8_us r 0 h15)
    (cut6_5_z_us r 0 6 h21)
    (cut6_4_z_us r 0 5 h23)
    (cut6_8_z_us r 0 4 h16)
    (cut6_0_z_8s r 0 h14)

theorem seed28601 (r : Model) : Yes (asgn r) (seeds 28601) :=
  moveClause r 28601 (sparseMask 0x5100ff013d01ab01c005db05ec06c006d0087d08f60957096e0b6b0c8d31b932b332b532e332e533333335338334733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6854 r) rfl
  let h9 := neg h (eq6853 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 8 0 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h7)
    (cut5_0_9_8s r h5)
    (cut5_9_z_us r 9 0 h15)
    (cut4_5_z_9s r 5 h11)
    (cut4_8_5_us r 4 h13)
    (cut4_0_5_8s r h8)
    (cut4_9_5_us r 0 h12)
    (cut8_5_z_9p r 4 h21)
    (cut8_4_z_us r 4 5 h17)
    (cut8_0_z_us r 4 8 h18)
    (cut8_9_z_up r 4 0 h24)
    (cut0_5_8_9s r h6)
    (cut0_4_8_5s r h9)
    (cut0_8_z_us r 8 4 h16)
    (cut0_9_8_us r 0 h14)
    (cut9_5_z_up r 0 9 h22)
    (cut9_4_z_up r 0 5 h20)
    (cut9_8_z_up r 0 4 h23)
    (cut9_0_z_up r 0 8 h19)

theorem seed28602 (r : Model) : Yes (asgn r) (seeds 28602) :=
  moveClause r 28602 (sparseMask 0xff013d05db05ec06c006d006f30791079e08e308f60901096e0b6b32b332d932e332e53349338333f135d335df388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq7189 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6814 r) rfl
  let h13 := neg h (eq6813 r) rfl
  let h14 := neg h (eq6808 r) rfl
  let h15 := neg h (eq6789 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 8 6 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h12)
    (cut5_8_9_us r 4 h10)
    (cut5_6_9_8s r h6)
    (cut5_9_z_6s r 9 h11)
    (cut4_5_z_9s r 5 h13)
    (cut4_8_5_us r 4 h15)
    (cut4_6_5_8s r h7)
    (cut4_9_5_6s r h8)
    (cut8_5_z_9p r 4 h20)
    (cut8_4_z_us r 4 5 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut6_5_8_9s r h5)
    (cut6_4_8_us r 5 h14)
    (cut6_8_z_us r 8 4 h16)
    (cut6_9_8_us r 6 h9)
    (cut9_5_z_up r 6 9 h21)
    (cut9_4_z_up r 6 5 h19)
    (cut9_8_z_up r 6 4 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed28603 (r : Model) : Yes (asgn r) (seeds 28603) :=
  moveClause r 28603 (sparseMask 0xff014105db06be06f3079108e3097509d00b6b32b332d932f332f5334d339733f535d535df38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq7190 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6822 r) rfl
  let h13 := neg h (eq6821 r) rfl
  let h14 := neg h (eq6808 r) rfl
  let h15 := neg h (eq6789 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 8 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h12)
    (cut5_8_10_us r 4 h10)
    (cut5_6_10_8s r h6)
    (cut5_10_z_6s r 10 h11)
    (cut4_5_z_10s r 5 h13)
    (cut4_8_5_us r 4 h15)
    (cut4_6_5_8s r h7)
    (cut4_10_5_6s r h8)
    (cut8_5_z_10p r 4 h19)
    (cut8_4_z_us r 4 5 h18)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut6_5_8_10s r h5)
    (cut6_4_8_us r 5 h14)
    (cut6_8_z_us r 8 4 h16)
    (cut6_10_8_us r 6 h9)
    (cut10_5_z_up r 6 10)
    (cut10_4_z_up r 6 5)
    (cut10_8_z_up r 6 4)
    (cut10_6_z_up r 6 8)

theorem seed28604 (r : Model) : Yes (asgn r) (seeds 28604) :=
  moveClause r 28604 (sparseMask 0xff014105db05ec06be08f60909096e09810b6b32b332f332f53387339735e335ed389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7202 r) rfl
  let h7 := neg h (eq7197 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 8 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h8)
    (cut5_9_10_8s r h5)
    (cut5_10_z_9s r 10 h9)
    (cut4_5_z_10s r 5 h11)
    (cut4_8_5_us r 4 h12)
    (cut4_9_5_8s r h7)
    (cut4_10_5_9s r h6)
    (cut8_5_z_10p r 4 h15)
    (cut8_4_z_us r 4 5 h13)
    (cut8_9_z_up r 4 8 h17)
    (cut8_10_z_9p r 4)
    (cut9_5_z_10p r 8)
    (cut9_4_z_up r 8 5 h14)
    (cut9_8_z_up r 8 4 h16)
    (cut9_10_z_up r 8 9)
    (cut10_5_z_up r 9 10)
    (cut10_4_z_up r 9 5)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)

theorem seed28605 (r : Model) : Yes (asgn r) (seeds 28605) :=
  moveClause r 28605 (sparseMask 0xff013105db06c106ff078e097d09d00b6b32b332b932bb32f93345338b338d33f5340d35e535ef3701) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6789 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 8 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h14)
    (cut5_8_6_us r 4 h12)
    (cut5_10_6_8s r h5)
    (cut5_6_z_10s r 6 h11)
    (cut4_5_z_6s r 5 h15)
    (cut4_8_5_us r 4 h16)
    (cut4_10_5_8s r h7)
    (cut4_6_5_10s r h6)
    (cut8_5_z_us r 4 6 h17)
    (cut8_4_z_us r 4 5 h18)
    (cut8_10_z_up r 4 8 h20)
    (cut8_6_z_10p r 4 h19)
    (cut10_5_z_up r 8 6)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut6_5_10_us r 6 h10)
    (cut6_4_10_us r 5 h13)
    (cut6_8_10_us r 4 h8)
    (cut6_10_z_8s r 10 h9)

theorem seed28606 (r : Model) : Yes (asgn r) (seeds 28606) :=
  moveClause r 28606 (sparseMask 0xff013505db06c107c7084808ec097d09cc09d00b6b32b332c532c732fd33573391339335e535f137ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6789 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 8 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h12)
    (cut5_8_7_us r 4 h10)
    (cut5_10_7_8s r h5)
    (cut5_7_z_10s r 7 h9)
    (cut4_5_z_7s r 5 h13)
    (cut4_8_5_us r 4 h14)
    (cut4_10_5_8s r h7)
    (cut4_7_5_10s r h6)
    (cut8_5_z_us r 4 7 h15)
    (cut8_4_z_us r 4 5 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h17)
    (cut10_5_z_up r 8 7)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_5_10_us r 7 h8)
    (cut7_4_10_us r 5 h11)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed28607 (r : Model) : Yes (asgn r) (seeds 28607) :=
  moveClause r 28607 (sparseMask 0xff013d05db06c0090f097d09d00b6b32b332e332e53383339b35e535f53895) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 8 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut5_10_9_8s r h5)
    (cut5_9_z_10s r 9 h8)
    (cut4_5_z_9s r 5 h11)
    (cut4_8_5_us r 4 h12)
    (cut4_10_5_8s r h7)
    (cut4_9_5_10s r h6)
    (cut8_5_z_9p r 4 h14)
    (cut8_4_z_us r 4 5 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_5_z_up r 8 9)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed28608 (r : Model) : Yes (asgn r) (seeds 28608) :=
  moveClause r 28608 (sparseMask 0x5b00ff013101c005b105ec069b06d0076f079e091309610b710bc7313d314532af32b532b932bb33373339334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6602 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 9 0 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_6_us r 5 h10)
    (cut5_9_6_us r 4 h7)
    (cut5_0_6_9s r h5)
    (cut5_6_z_us r 6 0 h18)
    (cut4_5_z_6s r 5 h11)
    (cut4_9_5_us r 4 h12)
    (cut4_0_5_9s r h8)
    (cut4_6_5_us r 0 h13)
    (cut9_5_z_up r 4 6 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_0_z_up r 4 9 h21)
    (cut9_6_z_up r 4 0 h24)
    (cut0_5_9_6s r h6)
    (cut0_4_9_5s r h9)
    (cut0_9_z_us r 9 4 h17)
    (cut0_6_9_us r 0 h15)
    (cut6_5_z_us r 0 6 h19)
    (cut6_4_z_us r 0 5 h20)
    (cut6_9_z_us r 0 4 h16)
    (cut6_0_z_9s r 0 h14)

theorem seed28609 (r : Model) : Yes (asgn r) (seeds 28609) :=
  moveClause r 28609 (sparseMask 0xff0141030b03e205ec092f09bf0ab30b7131f932b532b732f332f5339b3577357938bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAdj r.q 5 4 9 2 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut5_2_10_9s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut4_5_z_10s r 5 h11)
    (cut4_9_5_us r 4 h13)
    (cut4_2_5_9s r h7)
    (cut4_10_5_us r 2 h12)
    (cut9_5_z_10p r 4)
    (cut9_4_z_up r 4 5 h18)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut2_5_9_10s r h6)
    (cut2_4_9_5s r h8)
    (cut2_9_z_us r 9 4 h16)
    (cut2_10_9_us r 2 h14)
    (cut10_5_z_up r 2 10)
    (cut10_4_z_up r 2 5)
    (cut10_9_z_up r 2 4)
    (cut10_2_z_up r 2 9)

theorem seed28610 (r : Model) : Yes (asgn r) (seeds 28610) :=
  moveClause r 28610 (sparseMask 0xff014105ec06f9079e096109750b7132b532e932f332f5334d339b340335d535e738e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq7190 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6822 r) rfl
  let h13 := neg h (eq6821 r) rfl
  let h14 := neg h (eq6816 r) rfl
  let h15 := neg h (eq6790 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAdj r.q 5 4 9 6 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h12)
    (cut5_9_10_us r 4 h10)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h11)
    (cut4_5_z_10s r 5 h13)
    (cut4_9_5_us r 4 h15)
    (cut4_6_5_9s r h7)
    (cut4_10_5_6s r h8)
    (cut9_5_z_10p r 4)
    (cut9_4_z_up r 4 5 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut6_5_9_10s r h5)
    (cut6_4_9_us r 5 h14)
    (cut6_9_z_us r 9 4 h16)
    (cut6_10_9_us r 6 h9)
    (cut10_5_z_up r 6 10)
    (cut10_4_z_up r 6 5)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed28611 (r : Model) : Yes (asgn r) (seeds 28611) :=
  moveClause r 28611 (sparseMask 0xff013905db05ec06ae06c106d007c1084a0856086d08ee08f60969096e0b7132b532d332d532ed3357336f35d935e93893) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 9 7 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_8_us r 5 h11)
    (cut5_9_8_us r 4 h8)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h9)
    (cut4_5_z_8s r 5 h12)
    (cut4_9_5_us r 4 h13)
    (cut4_7_5_9s r h6)
    (cut4_8_5_7s r h7)
    (cut9_5_z_up r 4 8 h19)
    (cut9_4_z_up r 4 5 h17)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut7_5_9_8p r h18)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h14)
    (cut7_8_9_up r 7 h22)
    (cut8_5_z_us r 7 8 h15)
    (cut8_4_z_us r 7 5 h16)
    (cut8_9_z_up r 7 4 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed28612 (r : Model) : Yes (asgn r) (seeds 28612) :=
  moveClause r 28612 (sparseMask 0xff013105da05ec06c006d006f30790079e087308f6096e0b7132b532b932bb32d933493363336533f133ff35df35eb3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 9 8 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h14)
    (cut5_9_6_us r 4 h12)
    (cut5_8_6_9s r h5)
    (cut5_6_z_8s r 6 h11)
    (cut4_5_z_6s r 5 h15)
    (cut4_9_5_us r 4 h16)
    (cut4_8_5_9s r h6)
    (cut4_6_5_8s r h7)
    (cut9_5_z_up r 4 6 h20)
    (cut9_4_z_up r 4 5 h18)
    (cut9_8_z_up r 4 9 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut8_5_9_up r 6 h19)
    (cut8_4_9_up r 5 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut8_6_9_up r 8 h21)
    (cut6_5_8_us r 6 h10)
    (cut6_4_8_us r 5 h13)
    (cut6_9_8_us r 4 h9)
    (cut6_8_z_9s r 8 h8)

theorem seed28613 (r : Model) : Yes (asgn r) (seeds 28613) :=
  moveClause r 28613 (sparseMask 0xff013505da05ec06c006d007bb084a0856087308ee08f60968096e0b7132b532c532c732dd335b3369336b35e135eb37f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7196 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6790 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 9 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_7_us r 5 h12)
    (cut5_9_7_us r 4 h10)
    (cut5_8_7_9s r h5)
    (cut5_7_z_8s r 7 h9)
    (cut4_5_z_7s r 5 h13)
    (cut4_9_5_us r 4 h14)
    (cut4_8_5_9s r h6)
    (cut4_7_5_8s r h7)
    (cut9_5_z_up r 4 7 h18)
    (cut9_4_z_up r 4 5 h16)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h20)
    (cut8_5_9_up r 7 h17)
    (cut8_4_9_up r 5 h15)
    (cut8_9_z_up r 9 4 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_5_8_us r 7 h8)
    (cut7_4_8_us r 5 h11)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed28614 (r : Model) : Yes (asgn r) (seeds 28614) :=
  moveClause r 28614 (sparseMask 0xff014105da05ec087308f6096e097d0b7132b532f332f53373339b35e535eb38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 5 4 9 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h8)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)
    (cut4_5_z_10s r 5 h11)
    (cut4_9_5_us r 4 h12)
    (cut4_8_5_9s r h6)
    (cut4_10_5_8s r h7)
    (cut9_5_z_10p r 4)
    (cut9_4_z_up r 4 5 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_5_9_10p r )
    (cut8_4_9_up r 5 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_5_z_up r 8 10)
    (cut10_4_z_up r 8 5)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed28615 (r : Model) : Yes (asgn r) (seeds 28615) :=
  moveClause r 28615 (sparseMask 0xff013105ec06d006ff09810b7132b532b932bb32f93349338b338d3403341135ed35ef3707) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAdj r.q 5 4 9 10 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h14)
    (cut5_9_6_us r 4 h12)
    (cut5_10_6_9s r h5)
    (cut5_6_z_10s r 6 h11)
    (cut4_5_z_6s r 5 h15)
    (cut4_9_5_us r 4 h16)
    (cut4_10_5_9s r h7)
    (cut4_6_5_10s r h6)
    (cut9_5_z_up r 4 6 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut10_5_z_up r 9 6)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut6_5_10_us r 6 h10)
    (cut6_4_10_us r 5 h13)
    (cut6_9_10_us r 4 h8)
    (cut6_10_z_9s r 10 h9)

theorem seed28616 (r : Model) : Yes (asgn r) (seeds 28616) :=
  moveClause r 28616 (sparseMask 0xff013d031105ec06d00957099d0aaf0b75322932b532b732e332e533873587358938bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7152 r) rfl
  let h8 := neg h (eq7151 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6720 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAdj r.q 5 4 10 2 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut5_2_9_10s r h5)
    (cut5_9_z_us r 9 2 h16)
    (cut4_5_z_9s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut4_2_5_10s r h7)
    (cut4_9_5_us r 2 h13)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut2_5_10_9s r h6)
    (cut2_4_10_5s r h8)
    (cut2_10_z_us r 10 4 h15)
    (cut2_9_10_us r 2 h14)
    (cut9_5_z_up r 2 9 h18)
    (cut9_4_z_up r 2 5 h17)
    (cut9_10_z_up r 2 4)
    (cut9_2_z_10p r 2)

theorem seed28617 (r : Model) : Yes (asgn r) (seeds 28617) :=
  moveClause r 28617 (sparseMask 0xff013d041f05ec06d0095709a90b110b7532ad32b532b732e332e5338735c335c538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6786 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAdj r.q 5 4 10 3 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)
    (cut4_5_z_9s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut4_3_5_10s r h7)
    (cut4_9_5_us r 3 h13)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut3_5_10_9s r h6)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut3_9_10_us r 3 h14)
    (cut9_5_z_up r 3 9 h18)
    (cut9_4_z_up r 3 5 h17)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)

theorem seed28618 (r : Model) : Yes (asgn r) (seeds 28618) :=
  moveClause r 28618 (sparseMask 0xff013106ed07c709cd0b7532b732b932bb32cb32fd334d33513353339333e73407340935d735f13709) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq6826 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6791 r) rfl
  let h20 := neg h (eq1256 r) rfl
  fiveTestAdj r.q 5 4 10 7 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h17)
    (cut5_10_6_us r 4 h14)
    (cut5_7_6_10s r h5)
    (cut5_6_z_7s r 6 h13)
    (cut4_5_z_6s r 5 h18)
    (cut4_10_5_us r 4 h19)
    (cut4_7_5_10s r h6)
    (cut4_6_5_7s r h7)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut7_5_10_us r 6 h11)
    (cut7_4_10_us r 5 h15)
    (cut7_10_z_us r 10 4 h20)
    (cut7_6_10_us r 7 h8)
    (cut6_5_7_us r 6 h12)
    (cut6_4_7_us r 5 h16)
    (cut6_10_7_us r 4 h10)
    (cut6_7_z_10s r 7 h9)

theorem seed28619 (r : Model) : Yes (asgn r) (seeds 28619) :=
  moveClause r 28619 (sparseMask 0xff013105d806be06f3078e087909d00b7532b732b932bb32d9334d3363336533f5340d35df35f3370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6791 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 10 8 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h14)
    (cut5_10_6_us r 4 h12)
    (cut5_8_6_10s r h5)
    (cut5_6_z_8s r 6 h11)
    (cut4_5_z_6s r 5 h15)
    (cut4_10_5_us r 4 h16)
    (cut4_8_5_10s r h6)
    (cut4_6_5_8s r h7)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_6_z_up r 4 8)
    (cut8_5_10_up r 6 h18)
    (cut8_4_10_up r 5 h17)
    (cut8_10_z_up r 10 4 h20)
    (cut8_6_10_up r 8 h19)
    (cut6_5_8_us r 6 h10)
    (cut6_4_8_us r 5 h13)
    (cut6_10_8_us r 4 h9)
    (cut6_8_z_10s r 8 h8)

theorem seed28620 (r : Model) : Yes (asgn r) (seeds 28620) :=
  moveClause r 28620 (sparseMask 0xff013d05d805ec06d00879090909d00b7532b732e332e5336f338735e335f338ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7205 r) rfl
  let h7 := neg h (eq7197 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq749 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 5 4 10 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h8)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h9)
    (cut4_5_z_9s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut4_8_5_10s r h6)
    (cut4_9_5_8s r h7)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_5_10_9p r )
    (cut8_4_10_up r 5 h13)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut9_5_z_up r 8 9 h15)
    (cut9_4_z_up r 8 5 h14)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed28621 (r : Model) : Yes (asgn r) (seeds 28621) :=
  moveClause r 28621 (sparseMask 0xff013106f9090f0b7532b732b932bb32e9334d337733793403341135e735f5370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6816 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6791 r) rfl
  fiveTestAdj r.q 5 4 10 9 6 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_6_us r 5 h14)
    (cut5_10_6_us r 4 h12)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)
    (cut4_5_z_6s r 5 h15)
    (cut4_10_5_us r 4 h16)
    (cut4_9_5_10s r h6)
    (cut4_6_5_9s r h7)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut9_5_10_up r 6)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut6_5_9_us r 6 h10)
    (cut6_4_9_us r 5 h13)
    (cut6_10_9_us r 4 h9)
    (cut6_9_z_10s r 9 h8)

theorem seed28622 (r : Model) : Yes (asgn r) (seeds 28622) :=
  moveClause r 28622 (sparseMask 0xff013905da06c00873090f0b7532b732d332d53373338335eb35f5389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7201 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTestAdj r.q 5 4 10 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h9)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h8)
    (cut4_5_z_8s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut4_9_5_10s r h6)
    (cut4_8_5_9s r h7)
    (cut10_5_z_up r 4 8)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut9_5_10_up r 8)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_8_10_up r 9)
    (cut8_5_9_up r 8 h14)
    (cut8_4_9_up r 5 h13)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)

theorem seed28623 (r : Model) : Yes (asgn r) (seeds 28623) :=
  moveClause r 28623 (sparseMask 0x37013d029902d403a703e206d006e7079e092f0957096109e30aaf30e330e5314131d931dd323d323f33773379362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 6 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h8)
    (cut5_1_9_6s r h5)
    (cut5_2_9_us r 1 h11)
    (cut5_9_z_us r 9 2 h17)
    (cut6_5_z_9s r 5 h7)
    (cut6_1_z_us r 5 6 h20)
    (cut6_2_z_us r 5 1 h19)
    (cut6_9_z_us r 5 2 h16)
    (cut1_5_6_9s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut1_2_6_us r 1 h10)
    (cut1_9_6_us r 2 h13)
    (cut2_5_z_9s r 1 h12)
    (cut2_6_z_5s r 1 h14)
    (cut2_1_z_6s r 1 h9)
    (cut2_9_z_us r 1 2 h18)
    (cut9_5_z_up r 2 9 h23)
    (cut9_6_z_up r 2 5 h24)
    (cut9_1_z_up r 2 6 h21)
    (cut9_2_z_up r 2 1 h22)

theorem seed28624 (r : Model) : Yes (asgn r) (seeds 28624) :=
  moveClause r 28624 (sparseMask 0x370141029905b106e709b509bf09c70a0d0b7530e33119311d314b32af32f332f5338b338d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6586 r) rfl
  let h14 := neg h (eq6584 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 6 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h8)
    (cut5_1_10_6s r h5)
    (cut5_4_10_us r 1 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut6_5_z_10s r 5 h7)
    (cut6_1_z_us r 5 6 h20)
    (cut6_4_z_us r 5 1 h19)
    (cut6_10_z_us r 5 4 h16)
    (cut1_5_6_10s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut1_4_6_us r 1 h14)
    (cut1_10_6_us r 4 h12)
    (cut4_5_z_10s r 1 h10)
    (cut4_6_z_5s r 1 h11)
    (cut4_1_z_6s r 1 h13)
    (cut4_10_z_us r 1 4 h18)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)

theorem seed28625 (r : Model) : Yes (asgn r) (seeds 28625) :=
  moveClause r 28625 (sparseMask 0x8f0135016d018f03a703bd06af06e7078107cb082d083d09d10c0b307d308330e130e530e930f1312f3351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 6 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_7_us r 5 h8)
    (cut5_2_7_6s r h5)
    (cut5_0_7_us r 2 h10)
    (cut5_7_z_us r 7 0 h17)
    (cut6_5_z_7s r 5 h7)
    (cut6_2_z_us r 5 6 h22)
    (cut6_0_z_us r 5 2 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut2_5_6_7s r h6)
    (cut2_6_z_5s r 6 h12)
    (cut2_0_6_us r 2 h14)
    (cut2_7_6_us r 0 h9)
    (cut0_5_z_7s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut0_7_z_us r 2 0 h18)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_2_z_us r 0 6 h21)
    (cut7_0_z_us r 0 2 h23)

theorem seed28626 (r : Model) : Yes (asgn r) (seeds 28626) :=
  moveClause r 28626 (sparseMask 0x8f0139016d01ab03a703d106c106e70791087d08d508e309d10c4d307d308330e130e530f330fb3139336333653669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 6 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_8_us r 5 h8)
    (cut5_2_8_6s r h5)
    (cut5_0_8_us r 2 h10)
    (cut5_8_z_us r 8 0 h17)
    (cut6_5_z_8s r 5 h7)
    (cut6_2_z_us r 5 6 h22)
    (cut6_0_z_us r 5 2 h24)
    (cut6_8_z_us r 5 0 h16)
    (cut2_5_6_8s r h6)
    (cut2_6_z_5s r 6 h12)
    (cut2_0_6_us r 2 h14)
    (cut2_8_6_us r 0 h9)
    (cut0_5_z_8s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut0_8_z_us r 2 0 h18)
    (cut8_5_z_us r 0 8 h20)
    (cut8_6_z_us r 0 5 h19)
    (cut8_2_z_us r 0 6 h21)
    (cut8_0_z_us r 0 2 h23)

theorem seed28627 (r : Model) : Yes (asgn r) (seeds 28627) :=
  moveClause r 28627 (sparseMask 0x8f013d016d01c003a703e206d006e7079e09130957096109d10c8d307d308330e130e530fd3105314333773379367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 6 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h8)
    (cut5_2_9_6s r h5)
    (cut5_0_9_us r 2 h10)
    (cut5_9_z_us r 9 0 h17)
    (cut6_5_z_9s r 5 h7)
    (cut6_2_z_us r 5 6 h19)
    (cut6_0_z_us r 5 2 h20)
    (cut6_9_z_us r 5 0 h16)
    (cut2_5_6_9s r h6)
    (cut2_6_z_5s r 6 h12)
    (cut2_0_6_us r 2 h14)
    (cut2_9_6_us r 0 h9)
    (cut0_5_z_9s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut0_9_z_us r 2 0 h18)
    (cut9_5_z_up r 0 9 h23)
    (cut9_6_z_up r 0 5 h24)
    (cut9_2_z_up r 0 6 h22)
    (cut9_0_z_up r 0 2 h21)

theorem seed28628 (r : Model) : Yes (asgn r) (seeds 28628) :=
  moveClause r 28628 (sparseMask 0x8f013d03a706e7090f09c70ab330e5314d337733793387339b3411367b367d3695) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7274 r) rfl
  let h7 := neg h (eq7273 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAlt r.q 5 6 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_9_us r 5 h12)
    (cut5_2_9_6s r h6)
    (cut5_10_9_us r 2 h10)
    (cut5_9_z_10s r 9 h9)
    (cut6_5_z_9s r 5 h11)
    (cut6_2_z_us r 5 6 h16)
    (cut6_10_z_us r 5 2 h15)
    (cut6_9_z_10s r 5 h8)
    (cut2_5_6_9s r h7)
    (cut2_6_z_5s r 6 h14)
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut10_5_z_up r 2 9)
    (cut10_6_z_up r 2 5)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut9_5_10_up r 9)
    (cut9_6_10_up r 5)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)

theorem seed28629 (r : Model) : Yes (asgn r) (seeds 28629) :=
  moveClause r 28629 (sparseMask 0xc90135016d018f04af04c506af06e7078107cb082d083d09e90c0b307f308530e130e930f13233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6564 r) rfl
  let h12 := neg h (eq6560 r) rfl
  let h13 := neg h (eq6556 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 6 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_7_us r 5 h8)
    (cut5_3_7_6s r h5)
    (cut5_0_7_us r 3 h11)
    (cut5_7_z_us r 7 0 h17)
    (cut6_5_z_7s r 5 h7)
    (cut6_3_z_us r 5 6 h22)
    (cut6_0_z_us r 5 3 h24)
    (cut6_7_z_us r 5 0 h16)
    (cut3_5_6_7s r h6)
    (cut3_6_z_5s r 6 h10)
    (cut3_0_6_us r 3 h14)
    (cut3_7_6_us r 0 h9)
    (cut0_5_z_7s r 3 h12)
    (cut0_6_z_5s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_7_z_us r 3 0 h18)
    (cut7_5_z_us r 0 7 h20)
    (cut7_6_z_us r 0 5 h19)
    (cut7_3_z_us r 0 6 h21)
    (cut7_0_z_us r 0 3 h23)

theorem seed28630 (r : Model) : Yes (asgn r) (seeds 28630) :=
  moveClause r 28630 (sparseMask 0xc90135029902af04af04c506af06e7078107df082d083d0a370ac330e331113115316131653233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 6 3 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_7_us r 5 h8)
    (cut5_3_7_6s r h5)
    (cut5_1_7_us r 3 h11)
    (cut5_7_z_us r 7 1 h17)
    (cut6_5_z_7s r 5 h7)
    (cut6_3_z_us r 5 6 h22)
    (cut6_1_z_us r 5 3 h24)
    (cut6_7_z_us r 5 1 h16)
    (cut3_5_6_7s r h6)
    (cut3_6_z_5s r 6 h10)
    (cut3_1_6_us r 3 h13)
    (cut3_7_6_us r 1 h9)
    (cut1_5_z_7s r 3 h12)
    (cut1_6_z_5s r 3 h15)
    (cut1_3_z_6s r 3 h14)
    (cut1_7_z_us r 3 1 h18)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut7_3_z_us r 1 6 h21)
    (cut7_1_z_us r 1 3 h23)

theorem seed28631 (r : Model) : Yes (asgn r) (seeds 28631) :=
  moveClause r 28631 (sparseMask 0xc90141029904af06e7099109bf09c70a4d0ac330e331113115320b320f3233324f338b338d36c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 6 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h8)
    (cut5_3_10_6s r h5)
    (cut5_1_10_us r 3 h11)
    (cut5_10_z_us r 10 1 h17)
    (cut6_5_z_10s r 5 h7)
    (cut6_3_z_us r 5 6 h19)
    (cut6_1_z_us r 5 3 h20)
    (cut6_10_z_us r 5 1 h16)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h10)
    (cut3_1_6_us r 3 h13)
    (cut3_10_6_us r 1 h9)
    (cut1_5_z_10s r 3 h12)
    (cut1_6_z_5s r 3 h15)
    (cut1_3_z_6s r 3 h14)
    (cut1_10_z_us r 3 1 h18)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed28632 (r : Model) : Yes (asgn r) (seeds 28632) :=
  moveClause r 28632 (sparseMask 0xc9013d03a703e204af04ea06d006e7079e092f095709610aaf0ad130e53113311731d931dd3233324d3377337936b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6583 r) rfl
  let h14 := neg h (eq6581 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 6 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h8)
    (cut5_3_9_6s r h5)
    (cut5_2_9_us r 3 h11)
    (cut5_9_z_us r 9 2 h17)
    (cut6_5_z_9s r 5 h7)
    (cut6_3_z_us r 5 6 h19)
    (cut6_2_z_us r 5 3 h20)
    (cut6_9_z_us r 5 2 h16)
    (cut3_5_6_9s r h6)
    (cut3_6_z_5s r 6 h10)
    (cut3_2_6_us r 3 h13)
    (cut3_9_6_us r 2 h9)
    (cut2_5_z_9s r 3 h12)
    (cut2_6_z_5s r 3 h15)
    (cut2_3_z_6s r 3 h14)
    (cut2_9_z_us r 3 2 h18)
    (cut9_5_z_up r 2 9 h23)
    (cut9_6_z_up r 2 5 h24)
    (cut9_3_z_up r 2 6 h22)
    (cut9_2_z_up r 2 3 h21)

theorem seed28633 (r : Model) : Yes (asgn r) (seeds 28633) :=
  moveClause r 28633 (sparseMask 0xc9014103a704af06e7099d09bf09c70ab30ad130e531133117320d32113233324f338b338d36c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6583 r) rfl
  let h14 := neg h (eq6581 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 5 6 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h8)
    (cut5_3_10_6s r h5)
    (cut5_2_10_us r 3 h11)
    (cut5_10_z_us r 10 2 h17)
    (cut6_5_z_10s r 5 h7)
    (cut6_3_z_us r 5 6 h19)
    (cut6_2_z_us r 5 3 h20)
    (cut6_10_z_us r 5 2 h16)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h10)
    (cut3_2_6_us r 3 h13)
    (cut3_10_6_us r 2 h9)
    (cut2_5_z_10s r 3 h12)
    (cut2_6_z_5s r 3 h15)
    (cut2_3_z_6s r 3 h14)
    (cut2_10_z_us r 3 2 h18)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed28634 (r : Model) : Yes (asgn r) (seeds 28634) :=
  moveClause r 28634 (sparseMask 0xc9013d04af04c504ea06d006e70781079e083d0856090509690b0332333249335b33773379337d337f33e336a136b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6873 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6725 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 6 3 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h12)
    (cut5_3_9_6s r h5)
    (cut5_7_9_us r 3 h10)
    (cut5_9_z_7s r 9 h13)
    (cut6_5_z_9s r 5 h11)
    (cut6_3_z_us r 5 6 h20)
    (cut6_7_z_us r 5 3 h17)
    (cut6_9_z_7s r 5 h8)
    (cut3_5_6_9s r h6)
    (cut3_6_z_5s r 6 h15)
    (cut3_7_6_us r 3 h14)
    (cut3_9_6_7s r h7)
    (cut7_5_z_9s r 3 h9)
    (cut7_6_z_us r 3 5 h18)
    (cut7_3_z_us r 3 6 h19)
    (cut7_9_z_us r 3 7 h16)
    (cut9_5_z_up r 7 9 h22)
    (cut9_6_z_up r 7 5 h23)
    (cut9_3_z_up r 7 6 h21)
    (cut9_7_z_up r 7 3 h24)

theorem seed28635 (r : Model) : Yes (asgn r) (seeds 28635) :=
  moveClause r 28635 (sparseMask 0xc9014104af04c506e70781083d097909cd0b0332333249335f338b338d3391339333e736a336c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6875 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6725 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 5 6 3 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h12)
    (cut5_3_10_6s r h5)
    (cut5_7_10_us r 3 h10)
    (cut5_10_z_7s r 10 h13)
    (cut6_5_z_10s r 5 h11)
    (cut6_3_z_us r 5 6 h20)
    (cut6_7_z_us r 5 3 h17)
    (cut6_10_z_7s r 5 h8)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h15)
    (cut3_7_6_us r 3 h14)
    (cut3_10_6_7s r h7)
    (cut7_5_z_10s r 3 h9)
    (cut7_6_z_us r 3 5 h18)
    (cut7_3_z_us r 3 6 h19)
    (cut7_10_z_us r 3 7 h16)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed28636 (r : Model) : Yes (asgn r) (seeds 28636) :=
  moveClause r 28636 (sparseMask 0xc9013d04af04d904ea06c006d006e70791079e08e308f60909096e0b0b3233324b336f33773379338333f136af36b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7299 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6883 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 6 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h11)
    (cut5_3_9_6s r h5)
    (cut5_8_9_us r 3 h9)
    (cut5_9_z_8s r 9 h12)
    (cut6_5_z_9s r 5 h10)
    (cut6_3_z_us r 5 6 h18)
    (cut6_8_z_us r 5 3 h15)
    (cut6_9_z_8s r 5 h8)
    (cut3_5_6_9s r h6)
    (cut3_6_z_5s r 6 h14)
    (cut3_8_6_us r 3 h13)
    (cut3_9_6_8s r h7)
    (cut8_5_z_9p r 3 h20)
    (cut8_6_z_us r 3 5 h16)
    (cut8_3_z_us r 3 6 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_5_z_up r 8 9 h21)
    (cut9_6_z_up r 8 5 h22)
    (cut9_3_z_up r 8 6 h19)
    (cut9_8_z_up r 8 3 h23)

theorem seed28637 (r : Model) : Yes (asgn r) (seeds 28637) :=
  moveClause r 28637 (sparseMask 0xc9014104af04d906be06e7079108e3097d09d00b0b3233324b3373338b338d339733f536b136c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 6 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_3_10_6s r h5)
    (cut5_8_10_us r 3 h9)
    (cut5_10_z_8s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_3_z_us r 5 6 h18)
    (cut6_8_z_us r 5 3 h15)
    (cut6_10_z_8s r 5 h8)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h14)
    (cut3_8_6_us r 3 h13)
    (cut3_10_6_8s r h7)
    (cut8_5_z_10p r 3 h19)
    (cut8_6_z_us r 3 5 h16)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed28638 (r : Model) : Yes (asgn r) (seeds 28638) :=
  moveClause r 28638 (sparseMask 0xc9013504af04ea06d006e7079e07c10856096109690b113233324d329133513353335b337d337f33f933fb369b369d36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6772 r) rfl
  let h16 := neg h (eq6738 r) rfl
  let h17 := neg h (eq6725 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 6 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h14)
    (cut5_3_7_6s r h6)
    (cut5_9_7_us r 3 h12)
    (cut5_7_z_9s r 7 h11)
    (cut6_5_z_7s r 5 h13)
    (cut6_3_z_us r 5 6 h20)
    (cut6_9_z_us r 5 3 h19)
    (cut6_7_z_9s r 5 h9)
    (cut3_5_6_7s r h7)
    (cut3_6_z_5s r 6 h17)
    (cut3_9_6_us r 3 h16)
    (cut3_7_6_9s r h5)
    (cut9_5_z_up r 3 7 h22)
    (cut9_6_z_up r 3 5 h23)
    (cut9_3_z_up r 3 6 h21)
    (cut9_7_z_up r 3 9 h24)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h8)
    (cut7_3_9_us r 6 h15)
    (cut7_9_z_us r 9 3 h18)

theorem seed28639 (r : Model) : Yes (asgn r) (seeds 28639) :=
  moveClause r 28639 (sparseMask 0xc9013904af04d804ea06c006d006e70790079e087308f60961096e0b113233324d33633365336f338333ff36a936ab36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7297 r) rfl
  let h7 := neg h (eq7296 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 6 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h12)
    (cut5_3_8_6s r h6)
    (cut5_9_8_us r 3 h10)
    (cut5_8_z_9s r 8 h9)
    (cut6_5_z_8s r 5 h11)
    (cut6_3_z_us r 5 6 h16)
    (cut6_9_z_us r 5 3 h15)
    (cut6_8_z_9s r 5 h8)
    (cut3_5_6_8s r h7)
    (cut3_6_z_5s r 6 h14)
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut9_5_z_up r 3 8 h20)
    (cut9_6_z_up r 3 5 h22)
    (cut9_3_z_up r 3 6 h18)
    (cut9_8_z_up r 3 9 h23)
    (cut8_5_9_up r 8 h19)
    (cut8_6_9_up r 5 h21)
    (cut8_3_9_up r 6 h17)
    (cut8_9_z_up r 9 3 h24)

end ElevenFiveSAT
