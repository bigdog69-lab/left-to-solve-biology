import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22405 (r : Model) : Yes (asgn r) (seeds 22405) :=
  moveClause r 22405 (sparseMask 0x5101aa01c0022302c202d4033103d003e2087308f60921092f096e09e109e30aaf309330953099309b31b731b931ef31f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6692 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6521 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 1 2 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_2_8_us r 1 h11)
    (cut0_9_8_us r 2 h7)
    (cut0_8_z_9s r 8 h8)
    (cut1_0_z_8s r 0 h10)
    (cut1_2_z_us r 0 1 h15)
    (cut1_9_z_us r 0 2 h14)
    (cut1_8_z_9s r 0 h6)
    (cut2_0_z_8s r 1 h9)
    (cut2_1_z_us r 1 0 h16)
    (cut2_9_z_us r 1 2 h13)
    (cut2_8_z_9s r 1 h5)
    (cut9_0_z_up r 2 8 h18)
    (cut9_1_z_up r 2 0 h20)
    (cut9_2_z_up r 2 1 h22)
    (cut9_8_z_up r 2 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_1_9_up r 0 h19)
    (cut8_2_9_up r 1 h21)
    (cut8_9_z_up r 9 2 h24)

theorem seed22410 (r : Model) : Yes (asgn r) (seeds 22410) :=
  moveClause r 22410 (sparseMask 0x65022302d4033103e20921092f098109e109e30aaf30ab30ad30b130b331f331f531f731f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6696 r) rfl
  let h6 := neg h (eq6695 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6533 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 1 2 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h12)
    (cut0_2_10_us r 1 h11)
    (cut0_9_10_us r 2 h8)
    (cut0_10_z_9s r 10 h7)
    (cut1_0_z_10s r 0 h10)
    (cut1_2_z_us r 0 1 h15)
    (cut1_9_z_us r 0 2 h14)
    (cut1_10_z_9s r 0 h6)
    (cut2_0_z_10s r 1 h9)
    (cut2_1_z_us r 1 0 h16)
    (cut2_9_z_us r 1 2 h13)
    (cut2_10_z_9s r 1 h5)
    (cut9_0_z_10p r 2)
    (cut9_1_z_up r 2 0 h17)
    (cut9_2_z_up r 2 1 h18)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_1_z_up r 9 0)
    (cut10_2_z_up r 9 1)
    (cut10_9_z_up r 9 2)

theorem seed22435 (r : Model) : Yes (asgn r) (seeds 22435) :=
  moveClause r 22435 (sparseMask 0x6900a30201022303150331052709850991099d09b509e109e309fd0ab330cb30cd3203320532073209) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6704 r) rfl
  let h6 := neg h (eq6703 r) rfl
  let h7 := neg h (eq6702 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6546 r) rfl
  let h10 := neg h (eq6545 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq275 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq83 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 2 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_2_z_us r 4 1 h16)
    (cut0_10_z_us r 4 2 h14)
    (cut0_4_z_10s r 4 h10)
    (cut1_0_z_us r 0 4 h20)
    (cut1_2_z_us r 0 1 h15)
    (cut1_10_z_us r 0 2 h13)
    (cut1_4_z_10s r 0 h8)
    (cut2_0_z_us r 1 4 h19)
    (cut2_1_z_us r 1 0 h17)
    (cut2_10_z_us r 1 2 h12)
    (cut2_4_z_10s r 1 h7)
    (cut10_0_z_up r 2 4)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_4_z_up r 2 10)
    (cut4_0_10_us r 4 h9)
    (cut4_1_10_us r 0 h6)
    (cut4_2_10_us r 1 h5)
    (cut4_10_z_us r 10 2 h11)

theorem seed22454 (r : Model) : Yes (asgn r) (seeds 22454) :=
  moveClause r 22454 (sparseMask 0x3d0223033106ff0991099d09c709e109e30ab3307b307d3081308331473149314f3213321532173219) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6712 r) rfl
  let h6 := neg h (eq6711 r) rfl
  let h7 := neg h (eq6710 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6506 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 0 1 2 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_2_6_us r 1 h14)
    (cut0_10_6_us r 2 h10)
    (cut0_6_z_10s r 6 h11)
    (cut1_0_z_6s r 0 h13)
    (cut1_2_z_us r 0 1 h19)
    (cut1_10_z_us r 0 2 h18)
    (cut1_6_z_10s r 0 h8)
    (cut2_0_z_6s r 1 h12)
    (cut2_1_z_us r 1 0 h20)
    (cut2_10_z_us r 1 2 h17)
    (cut2_6_z_10s r 1 h7)
    (cut10_0_z_up r 2 6)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut6_0_10_us r 6 h9)
    (cut6_1_10_us r 0 h6)
    (cut6_2_10_us r 1 h5)
    (cut6_10_z_us r 10 2 h16)

theorem seed22461 (r : Model) : Yes (asgn r) (seeds 22461) :=
  moveClause r 22461 (sparseMask 0x5101a6022302c0033103ce08790991099d09d009e109e30ab3309330953099309b31bf31c132233225) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6718 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6668 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6521 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 1 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_8_us r 0 h12)
    (cut0_2_8_us r 1 h11)
    (cut0_10_8_us r 2 h7)
    (cut0_8_z_10s r 8 h8)
    (cut1_0_z_8s r 0 h10)
    (cut1_2_z_us r 0 1 h15)
    (cut1_10_z_us r 0 2 h14)
    (cut1_8_z_10s r 0 h6)
    (cut2_0_z_8s r 1 h9)
    (cut2_1_z_us r 1 0 h16)
    (cut2_10_z_us r 1 2 h13)
    (cut2_8_z_10s r 1 h5)
    (cut10_0_z_up r 2 8)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_8_z_up r 2 10)
    (cut8_0_10_up r 8 h17)
    (cut8_1_10_up r 0 h18)
    (cut8_2_10_up r 1 h19)
    (cut8_10_z_up r 10 2 h20)

theorem seed22464 (r : Model) : Yes (asgn r) (seeds 22464) :=
  moveClause r 22464 (sparseMask 0x5b02230331090f0991099d09e109e30ab3309f30a130a530a731f331f532273229) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6720 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  fiveTest r.q 0 1 2 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_9_us r 0 h12)
    (cut0_2_9_us r 1 h11)
    (cut0_10_9_us r 2 h7)
    (cut0_9_z_10s r 9 h8)
    (cut1_0_z_9s r 0 h10)
    (cut1_2_z_us r 0 1 h15)
    (cut1_10_z_us r 0 2 h14)
    (cut1_9_z_10s r 0 h6)
    (cut2_0_z_9s r 1 h9)
    (cut2_1_z_us r 1 0 h16)
    (cut2_10_z_us r 1 2 h13)
    (cut2_9_z_10s r 1 h5)
    (cut10_0_z_up r 2 9)
    (cut10_1_z_up r 2 0)
    (cut10_2_z_up r 2 1)
    (cut10_9_z_up r 2 10)
    (cut9_0_10_up r 9)
    (cut9_1_10_up r 0)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)

theorem seed22465 (r : Model) : Yes (asgn r) (seeds 22465) :=
  moveClause r 22465 (sparseMask 0x650223024503310353043f045b09850991099d09a909e109f90ab30ad130ab30ad30af30b130b330b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6534 r) rfl
  let h6 := neg h (eq6533 r) rfl
  let h7 := neg h (eq6532 r) rfl
  let h8 := neg h (eq6531 r) rfl
  let h9 := neg h (eq6530 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1238 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq292 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 0 1 3 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h10)
    (cut0_3_10_us r 1 h8)
    (cut0_2_10_us r 3 h9)
    (cut0_10_z_us r 10 2 h14)
    (cut1_0_z_10s r 0 h7)
    (cut1_3_z_us r 0 1 h16)
    (cut1_2_z_us r 0 3 h18)
    (cut1_10_z_us r 0 2 h13)
    (cut3_0_z_10s r 1 h5)
    (cut3_1_z_us r 1 0 h19)
    (cut3_2_z_us r 1 3 h17)
    (cut3_10_z_us r 1 2 h11)
    (cut2_0_z_10s r 3 h6)
    (cut2_1_z_us r 3 0 h20)
    (cut2_3_z_us r 3 1 h15)
    (cut2_10_z_us r 3 2 h12)
    (cut10_0_z_up r 2 10)
    (cut10_1_z_up r 2 0)
    (cut10_3_z_up r 2 1)
    (cut10_2_z_up r 2 3)

theorem seed22466 (r : Model) : Yes (asgn r) (seeds 22466) :=
  moveClause r 22466 (sparseMask 0x6900a300dd0117020102230245026703150331035303750423043f045b047d052b05470563057f09d109e109f90adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq705 r) rfl
  let h6 := neg h (eq691 r) rfl
  let h7 := neg h (eq677 r) rfl
  let h8 := neg h (eq663 r) rfl
  let h9 := neg h (eq576 r) rfl
  let h10 := neg h (eq559 r) rfl
  let h11 := neg h (eq545 r) rfl
  let h12 := neg h (eq531 r) rfl
  let h13 := neg h (eq444 r) rfl
  let h14 := neg h (eq427 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := neg h (eq275 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq141 r) rfl
  let h22 := neg h (eq112 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h20)
    (cut0_3_z_us r 2 1 h12)
    (cut0_4_z_us r 2 3 h8)
    (cut0_2_z_us r 2 4 h16)
    (cut1_0_z_us r 0 2 h24)
    (cut1_3_z_us r 0 1 h11)
    (cut1_4_z_us r 0 3 h7)
    (cut1_2_z_us r 0 4 h15)
    (cut3_0_z_us r 1 2 h22)
    (cut3_1_z_us r 1 0 h18)
    (cut3_4_z_us r 1 3 h5)
    (cut3_2_z_us r 1 4 h14)
    (cut4_0_z_us r 3 2 h21)
    (cut4_1_z_us r 3 0 h17)
    (cut4_3_z_us r 3 1 h9)
    (cut4_2_z_us r 3 4 h13)
    (cut2_0_z_us r 4 2 h23)
    (cut2_1_z_us r 4 0 h19)
    (cut2_3_z_us r 4 1 h10)
    (cut2_4_z_us r 4 3 h6)

theorem seed22467 (r : Model) : Yes (asgn r) (seeds 22467) :=
  moveClause r 22467 (sparseMask 0x330145024502670281043f047d04970547057f05990625063d066d068509e109f90adf0b4d306f30733075307930b730b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6536 r) rfl
  let h6 := neg h (eq6535 r) rfl
  let h7 := neg h (eq6504 r) rfl
  let h8 := neg h (eq6502 r) rfl
  let h9 := neg h (eq6501 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq309 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 1 3 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_5_us r 0 h10)
    (cut0_3_5_us r 1 h9)
    (cut0_4_5_us r 3 h6)
    (cut0_5_z_us r 5 4 h14)
    (cut1_0_z_5s r 0 h8)
    (cut1_3_z_us r 0 1 h20)
    (cut1_4_z_us r 0 3 h17)
    (cut1_5_z_us r 0 4 h13)
    (cut3_0_z_5s r 1 h7)
    (cut3_1_z_us r 1 0 h23)
    (cut3_4_z_us r 1 3 h16)
    (cut3_5_z_us r 1 4 h12)
    (cut4_0_z_5s r 3 h5)
    (cut4_1_z_us r 3 0 h22)
    (cut4_3_z_us r 3 1 h19)
    (cut4_5_z_us r 3 4 h11)
    (cut5_0_z_us r 4 5 h24)
    (cut5_1_z_us r 4 0 h21)
    (cut5_3_z_us r 4 1 h18)
    (cut5_4_z_us r 4 3 h15)

theorem seed22468 (r : Model) : Yes (asgn r) (seeds 22468) :=
  moveClause r 22468 (sparseMask 0x3d016d024502670299043f047d04af0547057f05b1070307190745075b09e109f90adf0b59307b307f3081308530bb30bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6538 r) rfl
  let h6 := neg h (eq6537 r) rfl
  let h7 := neg h (eq6510 r) rfl
  let h8 := neg h (eq6508 r) rfl
  let h9 := neg h (eq6507 r) rfl
  let h10 := neg h (eq6505 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq309 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 3 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h10)
    (cut0_3_6_us r 1 h9)
    (cut0_4_6_us r 3 h6)
    (cut0_6_z_us r 6 4 h14)
    (cut1_0_z_6s r 0 h8)
    (cut1_3_z_us r 0 1 h20)
    (cut1_4_z_us r 0 3 h17)
    (cut1_6_z_us r 0 4 h13)
    (cut3_0_z_6s r 1 h7)
    (cut3_1_z_us r 1 0 h23)
    (cut3_4_z_us r 1 3 h16)
    (cut3_6_z_us r 1 4 h12)
    (cut4_0_z_6s r 3 h5)
    (cut4_1_z_us r 3 0 h22)
    (cut4_3_z_us r 3 1 h19)
    (cut4_6_z_us r 3 4 h11)
    (cut6_0_z_us r 4 6 h24)
    (cut6_1_z_us r 4 0 h21)
    (cut6_3_z_us r 4 1 h18)
    (cut6_4_z_us r 4 3 h15)

theorem seed22469 (r : Model) : Yes (asgn r) (seeds 22469) :=
  moveClause r 22469 (sparseMask 0x47018f0245026702af043f047d04c50547057f05c707cb07df0807081b09e109f90adf0b633087308b308d309130bf30c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6540 r) rfl
  let h6 := neg h (eq6539 r) rfl
  let h7 := neg h (eq6516 r) rfl
  let h8 := neg h (eq6514 r) rfl
  let h9 := neg h (eq6513 r) rfl
  let h10 := neg h (eq6511 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq309 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h10)
    (cut0_3_7_us r 1 h9)
    (cut0_4_7_us r 3 h6)
    (cut0_7_z_us r 7 4 h14)
    (cut1_0_z_7s r 0 h8)
    (cut1_3_z_us r 0 1 h20)
    (cut1_4_z_us r 0 3 h17)
    (cut1_7_z_us r 0 4 h13)
    (cut3_0_z_7s r 1 h7)
    (cut3_1_z_us r 1 0 h23)
    (cut3_4_z_us r 1 3 h16)
    (cut3_7_z_us r 1 4 h12)
    (cut4_0_z_7s r 3 h5)
    (cut4_1_z_us r 3 0 h22)
    (cut4_3_z_us r 3 1 h19)
    (cut4_7_z_us r 3 4 h11)
    (cut7_0_z_us r 4 7 h24)
    (cut7_1_z_us r 4 0 h21)
    (cut7_3_z_us r 4 1 h18)
    (cut7_4_z_us r 4 3 h15)

theorem seed22470 (r : Model) : Yes (asgn r) (seeds 22470) :=
  moveClause r 22470 (sparseMask 0x5101ab0245026702c3043f047d04d90547057f05db087d088f08b308c509e109f90adf0b6b309330973099309d30c330c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6542 r) rfl
  let h6 := neg h (eq6541 r) rfl
  let h7 := neg h (eq6522 r) rfl
  let h8 := neg h (eq6520 r) rfl
  let h9 := neg h (eq6519 r) rfl
  let h10 := neg h (eq6517 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1097 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq309 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h10)
    (cut0_3_8_us r 1 h9)
    (cut0_4_8_us r 3 h6)
    (cut0_8_z_us r 8 4 h14)
    (cut1_0_z_8s r 0 h8)
    (cut1_3_z_us r 0 1 h20)
    (cut1_4_z_us r 0 3 h17)
    (cut1_8_z_us r 0 4 h13)
    (cut3_0_z_8s r 1 h7)
    (cut3_1_z_us r 1 0 h23)
    (cut3_4_z_us r 1 3 h16)
    (cut3_8_z_us r 1 4 h12)
    (cut4_0_z_8s r 3 h5)
    (cut4_1_z_us r 3 0 h22)
    (cut4_3_z_us r 3 1 h19)
    (cut4_8_z_us r 3 4 h11)
    (cut8_0_z_us r 4 8 h24)
    (cut8_1_z_us r 4 0 h21)
    (cut8_3_z_us r 4 1 h18)
    (cut8_4_z_us r 4 3 h15)

theorem seed22471 (r : Model) : Yes (asgn r) (seeds 22471) :=
  moveClause r 22471 (sparseMask 0x5b01c00245026702d4043f047d04ea0547057f05ec09130921093d094b09e109f90adf0b71309f30a330a530a930c730c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6544 r) rfl
  let h6 := neg h (eq6543 r) rfl
  let h7 := neg h (eq6528 r) rfl
  let h8 := neg h (eq6526 r) rfl
  let h9 := neg h (eq6525 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 1 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h10)
    (cut0_3_9_us r 1 h9)
    (cut0_4_9_us r 3 h6)
    (cut0_9_z_us r 9 4 h14)
    (cut1_0_z_9s r 0 h8)
    (cut1_3_z_us r 0 1 h18)
    (cut1_4_z_us r 0 3 h16)
    (cut1_9_z_us r 0 4 h13)
    (cut3_0_z_9s r 1 h7)
    (cut3_1_z_us r 1 0 h20)
    (cut3_4_z_us r 1 3 h15)
    (cut3_9_z_us r 1 4 h12)
    (cut4_0_z_9s r 3 h5)
    (cut4_1_z_us r 3 0 h19)
    (cut4_3_z_us r 3 1 h17)
    (cut4_9_z_us r 3 4 h11)
    (cut9_0_z_up r 4 9 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_3_z_up r 4 1 h23)
    (cut9_4_z_up r 4 3 h24)

theorem seed22472 (r : Model) : Yes (asgn r) (seeds 22472) :=
  moveClause r 22472 (sparseMask 0x6502450267043f047d0547057f0985099109a909b509e109f90adf0b7530ab30af30b130b530cb30cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6546 r) rfl
  let h6 := neg h (eq6545 r) rfl
  let h7 := neg h (eq6534 r) rfl
  let h8 := neg h (eq6532 r) rfl
  let h9 := neg h (eq6531 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h10)
    (cut0_3_10_us r 1 h9)
    (cut0_4_10_us r 3 h6)
    (cut0_10_z_us r 10 4 h14)
    (cut1_0_z_10s r 0 h8)
    (cut1_3_z_us r 0 1 h18)
    (cut1_4_z_us r 0 3 h16)
    (cut1_10_z_us r 0 4 h13)
    (cut3_0_z_10s r 1 h7)
    (cut3_1_z_us r 1 0 h20)
    (cut3_4_z_us r 1 3 h15)
    (cut3_10_z_us r 1 4 h12)
    (cut4_0_z_10s r 3 h5)
    (cut4_1_z_us r 3 0 h19)
    (cut4_3_z_us r 3 1 h17)
    (cut4_10_z_us r 3 4 h11)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_3_z_up r 4 1)
    (cut10_4_z_up r 4 3)

theorem seed22477 (r : Model) : Yes (asgn r) (seeds 22477) :=
  moveClause r 22477 (sparseMask 0x6900dd014502010245028102f3038f0423043f04970625063d0655066d09d109e109f90aed3071307730d130d5322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6550 r) rfl
  let h8 := neg h (eq6548 r) rfl
  let h9 := neg h (eq6503 r) rfl
  let h10 := neg h (eq6500 r) rfl
  let h11 := neg h (eq824 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq589 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq531 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_3_z_us r 2 1 h17)
    (cut0_5_z_us r 2 3 h14)
    (cut0_2_z_5s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_3_z_us r 0 1 h16)
    (cut1_5_z_us r 0 3 h13)
    (cut1_2_z_5s r 0 h6)
    (cut3_0_z_us r 1 2 h23)
    (cut3_1_z_us r 1 0 h20)
    (cut3_5_z_us r 1 3 h11)
    (cut3_2_z_5s r 1 h7)
    (cut5_0_z_us r 3 2 h22)
    (cut5_1_z_us r 3 0 h19)
    (cut5_3_z_us r 3 1 h15)
    (cut5_2_z_us r 3 5 h18)
    (cut2_0_5_us r 2 h9)
    (cut2_1_5_us r 0 h5)
    (cut2_3_5_us r 1 h8)
    (cut2_5_z_us r 5 3 h12)

theorem seed22484 (r : Model) : Yes (asgn r) (seeds 22484) :=
  moveClause r 22484 (sparseMask 0x3d016d024502810299043f049704af063d066d069b06e7076f09e109f90aed307b307f3081308530df30e130e330e73233) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6725 r) rfl
  let h6 := neg h (eq6559 r) rfl
  let h7 := neg h (eq6557 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6510 r) rfl
  let h11 := neg h (eq6508 r) rfl
  let h12 := neg h (eq6507 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 3 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h13)
    (cut0_3_6_us r 1 h12)
    (cut0_5_6_us r 3 h9)
    (cut0_6_z_5s r 6 h8)
    (cut1_0_z_6s r 0 h11)
    (cut1_3_z_us r 0 1 h20)
    (cut1_5_z_us r 0 3 h17)
    (cut1_6_z_5s r 0 h7)
    (cut3_0_z_6s r 1 h10)
    (cut3_1_z_us r 1 0 h23)
    (cut3_5_z_us r 1 3 h16)
    (cut3_6_z_5s r 1 h5)
    (cut5_0_z_6s r 3 h6)
    (cut5_1_z_us r 3 0 h22)
    (cut5_3_z_us r 3 1 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_1_z_us r 5 0 h21)
    (cut6_3_z_us r 5 1 h18)
    (cut6_5_z_us r 5 3 h15)

theorem seed22486 (r : Model) : Yes (asgn r) (seeds 22486) :=
  moveClause r 22486 (sparseMask 0x47018f0245028102af043f049704c5063d066d06af07b1082d09e109f90aed3087308b308d309130e930eb30ed30f13235) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6726 r) rfl
  let h6 := neg h (eq6564 r) rfl
  let h7 := neg h (eq6562 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6516 r) rfl
  let h11 := neg h (eq6514 r) rfl
  let h12 := neg h (eq6513 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_3_7_us r 1 h12)
    (cut0_5_7_us r 3 h9)
    (cut0_7_z_5s r 7 h8)
    (cut1_0_z_7s r 0 h11)
    (cut1_3_z_us r 0 1 h20)
    (cut1_5_z_us r 0 3 h17)
    (cut1_7_z_5s r 0 h7)
    (cut3_0_z_7s r 1 h10)
    (cut3_1_z_us r 1 0 h23)
    (cut3_5_z_us r 1 3 h16)
    (cut3_7_z_5s r 1 h5)
    (cut5_0_z_7s r 3 h6)
    (cut5_1_z_us r 3 0 h22)
    (cut5_3_z_us r 3 1 h19)
    (cut5_7_z_us r 3 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_1_z_us r 5 0 h21)
    (cut7_3_z_us r 5 1 h18)
    (cut7_5_z_us r 5 3 h15)

theorem seed22492 (r : Model) : Yes (asgn r) (seeds 22492) :=
  moveClause r 22492 (sparseMask 0x5b01c00245028102d4043f049704ea063d066d06d008fd095709e109f90aed309f30a330a530a930fd30ff310131053239) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6728 r) rfl
  let h6 := neg h (eq6574 r) rfl
  let h7 := neg h (eq6572 r) rfl
  let h8 := neg h (eq6571 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_3_9_us r 1 h12)
    (cut0_5_9_us r 3 h9)
    (cut0_9_z_5s r 9 h8)
    (cut1_0_z_9s r 0 h11)
    (cut1_3_z_us r 0 1 h18)
    (cut1_5_z_us r 0 3 h16)
    (cut1_9_z_5s r 0 h7)
    (cut3_0_z_9s r 1 h10)
    (cut3_1_z_us r 1 0 h20)
    (cut3_5_z_us r 1 3 h15)
    (cut3_9_z_5s r 1 h5)
    (cut5_0_z_9s r 3 h6)
    (cut5_1_z_us r 3 0 h19)
    (cut5_3_z_us r 3 1 h17)
    (cut5_9_z_us r 3 5 h14)
    (cut9_0_z_up r 5 9 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_3_z_up r 5 1 h23)
    (cut9_5_z_up r 5 3 h24)

theorem seed22494 (r : Model) : Yes (asgn r) (seeds 22494) :=
  moveClause r 22494 (sparseMask 0x6502450281043f0497063d066d097109bf09e109f90aed30ab30af30b130b531073109310b310f323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6579 r) rfl
  let h7 := neg h (eq6577 r) rfl
  let h8 := neg h (eq6576 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h13)
    (cut0_3_10_us r 1 h12)
    (cut0_5_10_us r 3 h9)
    (cut0_10_z_5s r 10 h8)
    (cut1_0_z_10s r 0 h11)
    (cut1_3_z_us r 0 1 h18)
    (cut1_5_z_us r 0 3 h16)
    (cut1_10_z_5s r 0 h7)
    (cut3_0_z_10s r 1 h10)
    (cut3_1_z_us r 1 0 h20)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h5)
    (cut5_0_z_10s r 3 h6)
    (cut5_1_z_us r 3 0 h19)
    (cut5_3_z_us r 3 1 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)

theorem seed22499 (r : Model) : Yes (asgn r) (seeds 22499) :=
  moveClause r 22499 (sparseMask 0x6900dd016d02010245029902f903a70423043f04af07030719072f074509d109e109f90af9307d308331133117323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6583 r) rfl
  let h8 := neg h (eq6581 r) rfl
  let h9 := neg h (eq6509 r) rfl
  let h10 := neg h (eq6506 r) rfl
  let h11 := neg h (eq932 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq601 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq531 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 3 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_3_z_us r 2 1 h17)
    (cut0_6_z_us r 2 3 h14)
    (cut0_2_z_6s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_3_z_us r 0 1 h16)
    (cut1_6_z_us r 0 3 h13)
    (cut1_2_z_6s r 0 h6)
    (cut3_0_z_us r 1 2 h23)
    (cut3_1_z_us r 1 0 h20)
    (cut3_6_z_us r 1 3 h11)
    (cut3_2_z_6s r 1 h7)
    (cut6_0_z_us r 3 2 h22)
    (cut6_1_z_us r 3 0 h19)
    (cut6_3_z_us r 3 1 h15)
    (cut6_2_z_us r 3 6 h18)
    (cut2_0_6_us r 2 h9)
    (cut2_1_6_us r 0 h5)
    (cut2_3_6_us r 1 h8)
    (cut2_6_z_us r 6 3 h12)

theorem seed22504 (r : Model) : Yes (asgn r) (seeds 22504) :=
  moveClause r 22504 (sparseMask 0x33016d02450299043f04af0609069b07190745076f09e109f90af9306f30733075307930df30e130e73121312532453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6559 r) rfl
  let h10 := neg h (eq6556 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 3 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_3_5_us r 1 h14)
    (cut0_6_5_us r 3 h10)
    (cut0_5_z_6s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_6_z_us r 0 3 h18)
    (cut1_5_z_6s r 0 h8)
    (cut3_0_z_5s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_6_z_us r 1 3 h17)
    (cut3_5_z_6s r 1 h6)
    (cut6_0_z_us r 3 5 h24)
    (cut6_1_z_us r 3 0 h22)
    (cut6_3_z_us r 3 1 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut5_0_6_us r 5 h9)
    (cut5_1_6_us r 0 h7)
    (cut5_3_6_us r 1 h5)
    (cut5_6_z_us r 6 3 h16)

theorem seed22508 (r : Model) : Yes (asgn r) (seeds 22508) :=
  moveClause r 22508 (sparseMask 0x5b01c00245029902d4043f04af04ea07190745079e0901096109e109f90af9309f30a330a530a9313d313f31413145324d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6738 r) rfl
  let h6 := neg h (eq6606 r) rfl
  let h7 := neg h (eq6604 r) rfl
  let h8 := neg h (eq6603 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 1 3 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_3_9_us r 1 h12)
    (cut0_6_9_us r 3 h9)
    (cut0_9_z_6s r 9 h8)
    (cut1_0_z_9s r 0 h11)
    (cut1_3_z_us r 0 1 h18)
    (cut1_6_z_us r 0 3 h16)
    (cut1_9_z_6s r 0 h7)
    (cut3_0_z_9s r 1 h10)
    (cut3_1_z_us r 1 0 h20)
    (cut3_6_z_us r 1 3 h15)
    (cut3_9_z_6s r 1 h5)
    (cut6_0_z_9s r 3 h6)
    (cut6_1_z_us r 3 0 h19)
    (cut6_3_z_us r 3 1 h17)
    (cut6_9_z_us r 3 6 h14)
    (cut9_0_z_up r 6 9 h21)
    (cut9_1_z_up r 6 0 h22)
    (cut9_3_z_up r 6 1 h23)
    (cut9_6_z_up r 6 3 h24)

theorem seed22510 (r : Model) : Yes (asgn r) (seeds 22510) :=
  moveClause r 22510 (sparseMask 0x6502450299043f04af07190745097509c709e109f90af930ab30af30b130b531473149314b314f324f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6739 r) rfl
  let h6 := neg h (eq6611 r) rfl
  let h7 := neg h (eq6609 r) rfl
  let h8 := neg h (eq6608 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 0 1 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_10_us r 0 h13)
    (cut0_3_10_us r 1 h12)
    (cut0_6_10_us r 3 h9)
    (cut0_10_z_6s r 10 h8)
    (cut1_0_z_10s r 0 h11)
    (cut1_3_z_us r 0 1 h18)
    (cut1_6_z_us r 0 3 h16)
    (cut1_10_z_6s r 0 h7)
    (cut3_0_z_10s r 1 h10)
    (cut3_1_z_us r 1 0 h20)
    (cut3_6_z_us r 1 3 h15)
    (cut3_10_z_6s r 1 h5)
    (cut6_0_z_10s r 3 h6)
    (cut6_1_z_us r 3 0 h19)
    (cut6_3_z_us r 3 1 h17)
    (cut6_10_z_us r 3 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)

theorem seed22515 (r : Model) : Yes (asgn r) (seeds 22515) :=
  moveClause r 22515 (sparseMask 0x6900dd018f0201024502af02ff03bd0423043f04c507cb07df07f3080709d109e109f90b033089308f3153315732513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6615 r) rfl
  let h8 := neg h (eq6613 r) rfl
  let h9 := neg h (eq6515 r) rfl
  let h10 := neg h (eq6512 r) rfl
  let h11 := neg h (eq1029 r) rfl
  let h12 := neg h (eq1019 r) rfl
  let h13 := neg h (eq1009 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq531 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 1 3 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 2 0 h21)
    (cut0_3_z_us r 2 1 h17)
    (cut0_7_z_us r 2 3 h14)
    (cut0_2_z_7s r 2 h10)
    (cut1_0_z_us r 0 2 h24)
    (cut1_3_z_us r 0 1 h16)
    (cut1_7_z_us r 0 3 h13)
    (cut1_2_z_7s r 0 h6)
    (cut3_0_z_us r 1 2 h23)
    (cut3_1_z_us r 1 0 h20)
    (cut3_7_z_us r 1 3 h11)
    (cut3_2_z_7s r 1 h7)
    (cut7_0_z_us r 3 2 h22)
    (cut7_1_z_us r 3 0 h19)
    (cut7_3_z_us r 3 1 h15)
    (cut7_2_z_us r 3 7 h18)
    (cut2_0_7_us r 2 h9)
    (cut2_1_7_us r 0 h5)
    (cut2_3_7_us r 1 h8)
    (cut2_7_z_us r 7 3 h12)

theorem seed22522 (r : Model) : Yes (asgn r) (seeds 22522) :=
  moveClause r 22522 (sparseMask 0x33018f024502af043f04c5060f06af07df0807082d09e109f90b03306f30733075307930e930eb30f1316131653259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6564 r) rfl
  let h10 := neg h (eq6561 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 3 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_3_5_us r 1 h14)
    (cut0_7_5_us r 3 h10)
    (cut0_5_z_7s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_7_z_us r 0 3 h18)
    (cut1_5_z_7s r 0 h8)
    (cut3_0_z_5s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_7_z_us r 1 3 h17)
    (cut3_5_z_7s r 1 h6)
    (cut7_0_z_us r 3 5 h24)
    (cut7_1_z_us r 3 0 h22)
    (cut7_3_z_us r 3 1 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut5_0_7_us r 5 h9)
    (cut5_1_7_us r 0 h7)
    (cut5_3_7_us r 1 h5)
    (cut5_7_z_us r 7 3 h16)

theorem seed22525 (r : Model) : Yes (asgn r) (seeds 22525) :=
  moveClause r 22525 (sparseMask 0x3d018f024502af043f04c506ed078107df0807083d09e109f90b03307b307f308130853129312b31313169316d325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6593 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 3 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_3_6_us r 1 h14)
    (cut0_7_6_us r 3 h10)
    (cut0_6_z_7s r 6 h11)
    (cut1_0_z_6s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_7_z_us r 0 3 h18)
    (cut1_6_z_7s r 0 h8)
    (cut3_0_z_6s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_7_z_us r 1 3 h17)
    (cut3_6_z_7s r 1 h6)
    (cut7_0_z_us r 3 6 h24)
    (cut7_1_z_us r 3 0 h22)
    (cut7_3_z_us r 3 1 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut6_0_7_us r 6 h9)
    (cut6_1_7_us r 0 h7)
    (cut6_3_7_us r 1 h5)
    (cut6_7_z_us r 7 3 h16)

theorem seed22528 (r : Model) : Yes (asgn r) (seeds 22528) :=
  moveClause r 22528 (sparseMask 0x5b01c0024502af02d4043f04c504ea07df080708560905096909e109f90b03309f30a330a530a9317b317d317f31833263) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6749 r) rfl
  let h6 := neg h (eq6637 r) rfl
  let h7 := neg h (eq6635 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 1 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h13)
    (cut0_3_9_us r 1 h12)
    (cut0_7_9_us r 3 h9)
    (cut0_9_z_7s r 9 h8)
    (cut1_0_z_9s r 0 h11)
    (cut1_3_z_us r 0 1 h18)
    (cut1_7_z_us r 0 3 h16)
    (cut1_9_z_7s r 0 h7)
    (cut3_0_z_9s r 1 h10)
    (cut3_1_z_us r 1 0 h20)
    (cut3_7_z_us r 1 3 h15)
    (cut3_9_z_7s r 1 h5)
    (cut7_0_z_9s r 3 h6)
    (cut7_1_z_us r 3 0 h19)
    (cut7_3_z_us r 3 1 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut9_0_z_up r 7 9 h21)
    (cut9_1_z_up r 7 0 h22)
    (cut9_3_z_up r 7 1 h23)
    (cut9_7_z_up r 7 3 h24)

theorem seed22537 (r : Model) : Yes (asgn r) (seeds 22537) :=
  moveClause r 22537 (sparseMask 0x3301ab024502c3043f04d9061506c1088f08b308d509e109f90b0b306f30733075307930f330f530fb319f31a3326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6566 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 3 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_3_5_us r 1 h14)
    (cut0_8_5_us r 3 h10)
    (cut0_5_z_8s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_8_z_us r 0 3 h18)
    (cut1_5_z_8s r 0 h8)
    (cut3_0_z_5s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_8_z_us r 1 3 h17)
    (cut3_5_z_8s r 1 h6)
    (cut8_0_z_us r 3 5 h24)
    (cut8_1_z_us r 3 0 h22)
    (cut8_3_z_us r 3 1 h20)
    (cut8_5_z_us r 3 8 h19)
    (cut5_0_8_us r 5 h9)
    (cut5_1_8_us r 0 h7)
    (cut5_3_8_us r 1 h5)
    (cut5_8_z_us r 8 3 h16)

theorem seed22540 (r : Model) : Yes (asgn r) (seeds 22540) :=
  moveClause r 22540 (sparseMask 0x3d01ab024502c3043f04d906f30791088f08b308e309e109f90b0b307b307f3081308531333135313b31a731ab32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6598 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6508 r) rfl
  let h14 := neg h (eq6507 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 3 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_6_us r 0 h15)
    (cut0_3_6_us r 1 h14)
    (cut0_8_6_us r 3 h10)
    (cut0_6_z_8s r 6 h11)
    (cut1_0_z_6s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_8_z_us r 0 3 h18)
    (cut1_6_z_8s r 0 h8)
    (cut3_0_z_6s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_8_z_us r 1 3 h17)
    (cut3_6_z_8s r 1 h6)
    (cut8_0_z_us r 3 6 h24)
    (cut8_1_z_us r 3 0 h22)
    (cut8_3_z_us r 3 1 h20)
    (cut8_6_z_us r 3 8 h19)
    (cut6_0_8_us r 6 h9)
    (cut6_1_8_us r 0 h7)
    (cut6_3_8_us r 1 h5)
    (cut6_8_z_us r 8 3 h16)

theorem seed22543 (r : Model) : Yes (asgn r) (seeds 22543) :=
  moveClause r 22543 (sparseMask 0x4701ab024502c3043f04d907bb084b088f08b308ef09e109f90b0b3087308b308d309131713173317931af31b332773279) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6760 r) rfl
  let h6 := neg h (eq6759 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6514 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1097 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_7_us r 0 h15)
    (cut0_3_7_us r 1 h14)
    (cut0_8_7_us r 3 h10)
    (cut0_7_z_8s r 7 h11)
    (cut1_0_z_7s r 0 h13)
    (cut1_3_z_us r 0 1 h21)
    (cut1_8_z_us r 0 3 h18)
    (cut1_7_z_8s r 0 h8)
    (cut3_0_z_7s r 1 h12)
    (cut3_1_z_us r 1 0 h23)
    (cut3_8_z_us r 1 3 h17)
    (cut3_7_z_8s r 1 h6)
    (cut8_0_z_us r 3 7 h24)
    (cut8_1_z_us r 3 0 h22)
    (cut8_3_z_us r 3 1 h20)
    (cut8_7_z_us r 3 8 h19)
    (cut7_0_8_us r 7 h9)
    (cut7_1_8_us r 0 h7)
    (cut7_3_8_us r 1 h5)
    (cut7_8_z_us r 8 3 h16)

theorem seed22554 (r : Model) : Yes (asgn r) (seeds 22554) :=
  moveClause r 22554 (sparseMask 0x6900dd01c00201024502d40423043f04ea052105ec09130921093d094b09e109f909fd0b1130c730c931cf31d332833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq292 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 1 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_z_us r 4 0 h18)
    (cut0_3_z_us r 4 1 h16)
    (cut0_9_z_us r 4 3 h14)
    (cut0_4_z_9s r 4 h10)
    (cut1_0_z_us r 0 4 h20)
    (cut1_3_z_us r 0 1 h15)
    (cut1_9_z_us r 0 3 h13)
    (cut1_4_z_9s r 0 h8)
    (cut3_0_z_us r 1 4 h19)
    (cut3_1_z_us r 1 0 h17)
    (cut3_9_z_us r 1 3 h12)
    (cut3_4_z_9s r 1 h6)
    (cut9_0_z_up r 3 4 h21)
    (cut9_1_z_up r 3 0 h22)
    (cut9_3_z_up r 3 1 h23)
    (cut9_4_z_up r 3 9 h24)
    (cut4_0_9_us r 4 h9)
    (cut4_1_9_us r 0 h7)
    (cut4_3_9_us r 1 h5)
    (cut4_9_z_us r 9 3 h11)

theorem seed22557 (r : Model) : Yes (asgn r) (seeds 22557) :=
  moveClause r 22557 (sparseMask 0x3301c0024502d4043f04ea061b06d00921093d095709e109f90b11306f30733075307930fd30ff310531d731db32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6502 r) rfl
  let h14 := neg h (eq6501 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 1 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_1_5_us r 0 h15)
    (cut0_3_5_us r 1 h14)
    (cut0_9_5_us r 3 h10)
    (cut0_5_z_9s r 5 h11)
    (cut1_0_z_5s r 0 h13)
    (cut1_3_z_us r 0 1 h19)
    (cut1_9_z_us r 0 3 h18)
    (cut1_5_z_9s r 0 h8)
    (cut3_0_z_5s r 1 h12)
    (cut3_1_z_us r 1 0 h20)
    (cut3_9_z_us r 1 3 h17)
    (cut3_5_z_9s r 1 h6)
    (cut9_0_z_up r 3 5 h21)
    (cut9_1_z_up r 3 0 h22)
    (cut9_3_z_up r 3 1 h23)
    (cut9_5_z_up r 3 9 h24)
    (cut5_0_9_us r 5 h9)
    (cut5_1_9_us r 0 h7)
    (cut5_3_9_us r 1 h5)
    (cut5_9_z_us r 9 3 h16)

end ElevenFiveSAT
