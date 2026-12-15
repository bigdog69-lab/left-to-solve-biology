import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25121 (r : Model) : Yes (asgn r) (seeds 25121) :=
  moveClause r 25121 (sparseMask 0x3301c0041904ea0621093d09bf0b150c8d30ff31073109310f329533233325339b38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 9 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h14)
    (cut0_3_5_9s r h9)
    (cut0_10_5_us r 3 h12)
    (cut0_5_z_10s r 5 h13)
    (cut9_0_z_up r 0 5 h17)
    (cut9_3_z_up r 0 9 h18)
    (cut9_10_z_up r 0 3)
    (cut9_5_z_10p r 0)
    (cut3_0_9_5s r h8)
    (cut3_9_z_us r 9 0 h16)
    (cut3_10_9_us r 3 h10)
    (cut3_5_9_10s r h6)
    (cut10_0_z_up r 3 5)
    (cut10_9_z_up r 3 0)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut5_0_10_us r 5 h11)
    (cut5_9_10_us r 0 h7)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed25126 (r : Model) : Yes (asgn r) (seeds 25126) :=
  moveClause r 25126 (sparseMask 0x6900a301c00201022302d40315033103e2052105ec09130921092f094b0a4f0a5f0b330c8d30c730c931cf31d131d331d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6678 r) rfl
  let h6 := neg h (eq6677 r) rfl
  let h7 := neg h (eq6676 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq275 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq83 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_4_z_9s r 1 h10)
    (cut0_2_z_us r 1 4 h16)
    (cut0_1_z_us r 1 2 h18)
    (cut9_0_z_up r 0 1 h21)
    (cut9_4_z_up r 0 9 h24)
    (cut9_2_z_up r 0 4 h23)
    (cut9_1_z_up r 0 2 h22)
    (cut4_0_9_us r 1 h9)
    (cut4_9_z_us r 9 0 h11)
    (cut4_2_9_us r 4 h5)
    (cut4_1_9_us r 2 h6)
    (cut2_0_z_us r 4 1 h19)
    (cut2_9_z_us r 4 0 h12)
    (cut2_4_z_9s r 4 h7)
    (cut2_1_z_us r 4 2 h17)
    (cut1_0_z_us r 2 1 h20)
    (cut1_9_z_us r 2 0 h13)
    (cut1_4_z_9s r 2 h8)
    (cut1_2_z_us r 2 4 h15)

theorem seed25127 (r : Model) : Yes (asgn r) (seeds 25127) :=
  moveClause r 25127 (sparseMask 0x25010f03e205ec092f094b0985099d0ab30b330c8d30ad30b331d131d531f332f134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 0 9 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_4_10_9s r h6)
    (cut0_2_10_us r 4 h12)
    (cut0_10_z_us r 10 2 h14)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h18)
    (cut9_2_z_up r 0 4 h17)
    (cut9_10_z_up r 0 2)
    (cut4_0_9_10s r h5)
    (cut4_9_z_us r 9 0 h15)
    (cut4_2_9_us r 4 h9)
    (cut4_10_9_us r 2 h7)
    (cut2_0_z_10s r 4 h11)
    (cut2_9_z_us r 4 0 h16)
    (cut2_4_z_9s r 4 h10)
    (cut2_10_z_us r 4 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_4_z_up r 2 9)
    (cut10_2_z_up r 2 4)

theorem seed25128 (r : Model) : Yes (asgn r) (seeds 25128) :=
  moveClause r 25128 (sparseMask 0x6900dd01c00201024502d40423043f04ea052105ec09130921093d094b0a4f0ac30b410c8d30c730c931cf31d332833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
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
  fiveTest r.q 0 9 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_4_z_9s r 1 h10)
    (cut0_3_z_us r 1 4 h16)
    (cut0_1_z_us r 1 3 h18)
    (cut9_0_z_up r 0 1 h21)
    (cut9_4_z_up r 0 9 h24)
    (cut9_3_z_up r 0 4 h23)
    (cut9_1_z_up r 0 3 h22)
    (cut4_0_9_us r 1 h9)
    (cut4_9_z_us r 9 0 h11)
    (cut4_3_9_us r 4 h5)
    (cut4_1_9_us r 3 h7)
    (cut3_0_z_us r 4 1 h19)
    (cut3_9_z_us r 4 0 h12)
    (cut3_4_z_9s r 4 h6)
    (cut3_1_z_us r 4 3 h17)
    (cut1_0_z_us r 3 1 h20)
    (cut1_9_z_us r 3 0 h13)
    (cut1_4_z_9s r 3 h8)
    (cut1_3_z_us r 3 4 h15)

theorem seed25129 (r : Model) : Yes (asgn r) (seeds 25129) :=
  moveClause r 25129 (sparseMask 0xa300dd01c00315035303e20423045b04ea052105ec0913092f093d094b09d10ad10b410c8d30c730c931d131d532833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq112 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_4_z_9s r 2 h10)
    (cut0_3_z_us r 2 4 h16)
    (cut0_2_z_us r 2 3 h18)
    (cut9_0_z_up r 0 2 h21)
    (cut9_4_z_up r 0 9 h24)
    (cut9_3_z_up r 0 4 h23)
    (cut9_2_z_up r 0 3 h22)
    (cut4_0_9_us r 2 h9)
    (cut4_9_z_us r 9 0 h11)
    (cut4_3_9_us r 4 h5)
    (cut4_2_9_us r 3 h7)
    (cut3_0_z_us r 4 2 h19)
    (cut3_9_z_us r 4 0 h12)
    (cut3_4_z_9s r 4 h6)
    (cut3_2_z_us r 4 3 h17)
    (cut2_0_z_us r 3 2 h20)
    (cut2_9_z_us r 3 0 h13)
    (cut2_4_z_9s r 3 h8)
    (cut2_3_z_us r 3 4 h15)

theorem seed25130 (r : Model) : Yes (asgn r) (seeds 25130) :=
  moveClause r 25130 (sparseMask 0x33014501c0049704ea052105ec0625066d06d0093d094b09570aed0b410c8d3073307930ff3283328532e332e533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6814 r) rfl
  let h8 := neg h (eq6813 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 4 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_5_us r 0 h11)
    (cut0_4_5_9s r h6)
    (cut0_3_5_us r 4 h13)
    (cut0_5_z_us r 5 3 h18)
    (cut9_0_z_up r 0 5 h21)
    (cut9_4_z_up r 0 9 h23)
    (cut9_3_z_up r 0 4 h22)
    (cut9_5_z_up r 0 3 h24)
    (cut4_0_9_5s r h5)
    (cut4_9_z_us r 9 0 h15)
    (cut4_3_9_us r 4 h9)
    (cut4_5_9_us r 3 h8)
    (cut3_0_z_5s r 4 h12)
    (cut3_9_z_us r 4 0 h16)
    (cut3_4_z_9s r 4 h10)
    (cut3_5_z_us r 4 3 h17)
    (cut5_0_z_us r 3 5 h20)
    (cut5_9_z_us r 3 0 h14)
    (cut5_4_z_9s r 3 h7)
    (cut5_3_z_us r 3 4 h19)

theorem seed25131 (r : Model) : Yes (asgn r) (seeds 25131) :=
  moveClause r 25131 (sparseMask 0x5101ab01c004d904ea052105da05ec087d08b308f6093d094b096e0b0b0b410c8d3097309d31b93283328532ef346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 4 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_4_8_9s r h6)
    (cut0_3_8_us r 4 h12)
    (cut0_8_z_us r 8 3 h16)
    (cut9_0_z_up r 0 8 h19)
    (cut9_4_z_up r 0 9 h22)
    (cut9_3_z_up r 0 4 h20)
    (cut9_8_z_up r 0 3 h23)
    (cut4_0_9_8s r h5)
    (cut4_9_z_us r 9 0 h13)
    (cut4_3_9_us r 4 h8)
    (cut4_8_9_us r 3 h7)
    (cut3_0_z_8s r 4 h11)
    (cut3_9_z_us r 4 0 h14)
    (cut3_4_z_9s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_0_z_us r 3 8 h18)
    (cut8_9_z_up r 3 0 h24)
    (cut8_4_z_9p r 3 h21)
    (cut8_3_z_us r 3 4 h17)

theorem seed25132 (r : Model) : Yes (asgn r) (seeds 25132) :=
  moveClause r 25132 (sparseMask 0x6504ea052105ec093d094b098509a90b150b410c8d30af30b531f33283328532f134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_4_10_9s r h6)
    (cut0_3_10_us r 4 h12)
    (cut0_10_z_us r 10 3 h14)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h18)
    (cut9_3_z_up r 0 4 h17)
    (cut9_10_z_up r 0 3)
    (cut4_0_9_10s r h5)
    (cut4_9_z_us r 9 0 h15)
    (cut4_3_9_us r 4 h8)
    (cut4_10_9_us r 3 h7)
    (cut3_0_z_10s r 4 h11)
    (cut3_9_z_us r 4 0 h16)
    (cut3_4_z_9s r 4 h9)
    (cut3_10_z_us r 4 3 h13)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_4_z_up r 3 9)
    (cut10_3_z_up r 3 4)

theorem seed25133 (r : Model) : Yes (asgn r) (seeds 25133) :=
  moveClause r 25133 (sparseMask 0x14501c002f3038f03e2052105ec0625065506d00913094b095709d10b4d0c8d3071307730c730c9310332e332e535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6814 r) rfl
  let h8 := neg h (eq6813 r) rfl
  let h9 := neg h (eq6573 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_4_z_9s r 2 h11)
    (cut0_5_z_us r 2 4 h18)
    (cut0_2_z_5s r 2 h13)
    (cut9_0_z_up r 0 2 h21)
    (cut9_4_z_up r 0 9 h23)
    (cut9_5_z_up r 0 4 h24)
    (cut9_2_z_up r 0 5 h22)
    (cut4_0_9_us r 2 h10)
    (cut4_9_z_us r 9 0 h15)
    (cut4_5_9_us r 4 h8)
    (cut4_2_9_5s r h5)
    (cut5_0_z_us r 4 2 h20)
    (cut5_9_z_us r 4 0 h14)
    (cut5_4_z_9s r 4 h7)
    (cut5_2_z_us r 4 5 h19)
    (cut2_0_5_us r 2 h12)
    (cut2_9_5_us r 0 h9)
    (cut2_4_5_9s r h6)
    (cut2_5_z_us r 5 4 h17)

theorem seed25134 (r : Model) : Yes (asgn r) (seeds 25134) :=
  moveClause r 25134 (sparseMask 0x16d01c002f903a703e2052105ec0703072f079e0913094b096109d10b590c8d307d308330c730c9314332e732e936773679) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7272 r) rfl
  let h6 := neg h (eq7271 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_4_z_9s r 2 h11)
    (cut0_6_z_us r 2 4 h18)
    (cut0_2_z_6s r 2 h13)
    (cut9_0_z_up r 0 2 h21)
    (cut9_4_z_up r 0 9 h23)
    (cut9_6_z_up r 0 4 h24)
    (cut9_2_z_up r 0 6 h22)
    (cut4_0_9_us r 2 h10)
    (cut4_9_z_us r 9 0 h15)
    (cut4_6_9_us r 4 h8)
    (cut4_2_9_6s r h5)
    (cut6_0_z_us r 4 2 h20)
    (cut6_9_z_us r 4 0 h14)
    (cut6_4_z_9s r 4 h7)
    (cut6_2_z_us r 4 6 h19)
    (cut2_0_6_us r 2 h12)
    (cut2_9_6_us r 0 h9)
    (cut2_4_6_9s r h6)
    (cut2_6_z_us r 6 4 h17)

theorem seed25135 (r : Model) : Yes (asgn r) (seeds 25135) :=
  moveClause r 25135 (sparseMask 0x65052105ec079e094b0961097509c70b590c8d31473149314f31f332e732e93493349536eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7329 r) rfl
  let h6 := neg h (eq7030 r) rfl
  let h7 := neg h (eq7029 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_4_10_9s r h7)
    (cut0_6_10_us r 4 h13)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h17)
    (cut9_6_z_up r 0 4 h18)
    (cut9_10_z_up r 0 6)
    (cut4_0_9_10s r h6)
    (cut4_9_z_us r 9 0 h16)
    (cut4_6_9_us r 4 h9)
    (cut4_10_9_6s r h5)
    (cut6_0_z_10s r 4 h11)
    (cut6_9_z_us r 4 0 h15)
    (cut6_4_z_9s r 4 h8)
    (cut6_10_z_us r 4 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_4_z_up r 6 9)
    (cut10_6_z_up r 6 4)

theorem seed25136 (r : Model) : Yes (asgn r) (seeds 25136) :=
  moveClause r 25136 (sparseMask 0x18f01c001eb02af02d4052105ec07cb07df08560913094b09690a4f0b630c8d3087308d30c730c9317f32eb32ed372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6635 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 4 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h16)
    (cut0_4_z_9s r 1 h11)
    (cut0_7_z_us r 1 4 h18)
    (cut0_1_z_7s r 1 h13)
    (cut9_0_z_up r 0 1 h21)
    (cut9_4_z_up r 0 9 h23)
    (cut9_7_z_up r 0 4 h24)
    (cut9_1_z_up r 0 7 h22)
    (cut4_0_9_us r 1 h10)
    (cut4_9_z_us r 9 0 h15)
    (cut4_7_9_us r 4 h8)
    (cut4_1_9_7s r h5)
    (cut7_0_z_us r 4 1 h20)
    (cut7_9_z_us r 4 0 h14)
    (cut7_4_z_9s r 4 h7)
    (cut7_1_z_us r 4 7 h19)
    (cut1_0_7_us r 1 h12)
    (cut1_9_7_us r 0 h9)
    (cut1_4_7_9s r h6)
    (cut1_7_z_us r 7 4 h17)

theorem seed25137 (r : Model) : Yes (asgn r) (seeds 25137) :=
  moveClause r 25137 (sparseMask 0x18f01c002ff03bd03e2052105ec07cb07f308560913094b096909d10b630c8d3089308f30c730c9318132eb32ed376f3771) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7396 r) rfl
  let h6 := neg h (eq7395 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_4_z_9s r 2 h11)
    (cut0_7_z_us r 2 4 h18)
    (cut0_2_z_7s r 2 h13)
    (cut9_0_z_up r 0 2 h21)
    (cut9_4_z_up r 0 9 h23)
    (cut9_7_z_up r 0 4 h24)
    (cut9_2_z_up r 0 7 h22)
    (cut4_0_9_us r 2 h10)
    (cut4_9_z_us r 9 0 h15)
    (cut4_7_9_us r 4 h8)
    (cut4_2_9_7s r h5)
    (cut7_0_z_us r 4 2 h20)
    (cut7_9_z_us r 4 0 h14)
    (cut7_4_z_9s r 4 h7)
    (cut7_2_z_us r 4 7 h19)
    (cut2_0_7_us r 2 h12)
    (cut2_9_7_us r 0 h9)
    (cut2_4_7_9s r h6)
    (cut2_7_z_us r 7 4 h17)

theorem seed25138 (r : Model) : Yes (asgn r) (seeds 25138) :=
  moveClause r 25138 (sparseMask 0x65052105ec0856094b0969097909cd0b630c8d31853187318d31f332eb32ed3493349537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq7030 r) rfl
  let h7 := neg h (eq7029 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_4_10_9s r h7)
    (cut0_7_10_us r 4 h13)
    (cut0_10_z_7s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h17)
    (cut9_7_z_up r 0 4 h18)
    (cut9_10_z_up r 0 7)
    (cut4_0_9_10s r h6)
    (cut4_9_z_us r 9 0 h16)
    (cut4_7_9_us r 4 h9)
    (cut4_10_9_7s r h5)
    (cut7_0_z_10s r 4 h11)
    (cut7_9_z_us r 4 0 h15)
    (cut7_4_z_9s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed25139 (r : Model) : Yes (asgn r) (seeds 25139) :=
  moveClause r 25139 (sparseMask 0x1ab01c001f102c302d4052105da05ec087d088f08f60913094b096e0a4f0b6b0c8d3093309930c730c931bb32ef38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 4 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_4_z_9s r 1 h10)
    (cut0_8_z_us r 1 4 h16)
    (cut0_1_z_8s r 1 h12)
    (cut9_0_z_up r 0 1 h19)
    (cut9_4_z_up r 0 9 h22)
    (cut9_8_z_up r 0 4 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut4_0_9_us r 1 h9)
    (cut4_9_z_us r 9 0 h13)
    (cut4_8_9_us r 4 h7)
    (cut4_1_9_8s r h5)
    (cut8_0_z_us r 4 1 h18)
    (cut8_9_z_up r 4 0 h24)
    (cut8_4_z_9p r 4 h21)
    (cut8_1_z_us r 4 8 h17)
    (cut1_0_8_us r 1 h11)
    (cut1_9_8_us r 0 h8)
    (cut1_4_8_9s r h6)
    (cut1_8_z_us r 8 4 h15)

theorem seed25140 (r : Model) : Yes (asgn r) (seeds 25140) :=
  moveClause r 25140 (sparseMask 0x1ab01c0030503d103e2052105da05ec087d08a108f60913094b096e09d10b6b0c8d3095309b30c730c931bd32ef38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_4_z_9s r 2 h10)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h12)
    (cut9_0_z_up r 0 2 h19)
    (cut9_4_z_up r 0 9 h22)
    (cut9_8_z_up r 0 4 h23)
    (cut9_2_z_up r 0 8 h20)
    (cut4_0_9_us r 2 h9)
    (cut4_9_z_us r 9 0 h13)
    (cut4_8_9_us r 4 h7)
    (cut4_2_9_8s r h5)
    (cut8_0_z_us r 4 2 h18)
    (cut8_9_z_up r 4 0 h24)
    (cut8_4_z_9p r 4 h21)
    (cut8_2_z_us r 4 8 h17)
    (cut2_0_8_us r 2 h11)
    (cut2_9_8_us r 0 h8)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed25141 (r : Model) : Yes (asgn r) (seeds 25141) :=
  moveClause r 25141 (sparseMask 0x3d01ab01c0052105da05ec06f30791079e08e308f6094b096e0b6b0c8d31333135313b313f32ef33c533c733f1387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h11)
    (cut0_4_6_9s r h9)
    (cut0_8_6_us r 4 h13)
    (cut0_6_z_8s r 6 h14)
    (cut9_0_z_up r 0 6 h19)
    (cut9_4_z_up r 0 9 h21)
    (cut9_8_z_up r 0 4 h23)
    (cut9_6_z_up r 0 8 h22)
    (cut4_0_9_6s r h8)
    (cut4_9_z_us r 9 0 h15)
    (cut4_8_9_us r 4 h10)
    (cut4_6_9_8s r h6)
    (cut8_0_z_us r 4 6 h18)
    (cut8_9_z_up r 4 0 h24)
    (cut8_4_z_9p r 4 h20)
    (cut8_6_z_us r 4 8 h17)
    (cut6_0_8_us r 6 h12)
    (cut6_9_8_us r 0 h7)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed25142 (r : Model) : Yes (asgn r) (seeds 25142) :=
  moveClause r 25142 (sparseMask 0x4701ab01c0052105c605da05ec07bb084b085608ef08f6094b0968096e0b6b0c8d317131733179317d32ef342f3431387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h9)
    (cut0_4_7_9s r h7)
    (cut0_8_7_us r 4 h11)
    (cut0_7_z_8s r 7 h12)
    (cut9_0_z_up r 0 7 h17)
    (cut9_4_z_up r 0 9 h20)
    (cut9_8_z_up r 0 4 h22)
    (cut9_7_z_up r 0 8 h21)
    (cut4_0_9_7s r h6)
    (cut4_9_z_us r 9 0 h13)
    (cut4_8_9_us r 4 h8)
    (cut4_7_9_8s r h5)
    (cut8_0_z_us r 4 7 h16)
    (cut8_9_z_up r 4 0 h24)
    (cut8_4_z_9p r 4 h19)
    (cut8_7_z_us r 4 8 h15)
    (cut7_0_8_us r 7 h10)
    (cut7_9_8_up r 0 h23)
    (cut7_4_8_9p r h18)
    (cut7_8_z_us r 8 4 h14)

theorem seed25143 (r : Model) : Yes (asgn r) (seeds 25143) :=
  moveClause r 25143 (sparseMask 0x6501a6052105da05ec08f6094b096e097d09d00b6b0c8d31bf31c131f332ef349334953881) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7030 r) rfl
  let h7 := neg h (eq7029 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h9)
    (cut0_4_10_9s r h7)
    (cut0_8_10_us r 4 h11)
    (cut0_10_z_8s r 10 h10)
    (cut9_0_z_10p r 0)
    (cut9_4_z_up r 0 9 h15)
    (cut9_8_z_up r 0 4 h16)
    (cut9_10_z_up r 0 8)
    (cut4_0_9_10s r h6)
    (cut4_9_z_us r 9 0 h12)
    (cut4_8_9_us r 4 h8)
    (cut4_10_9_8s r h5)
    (cut8_0_z_10p r 4 h13)
    (cut8_9_z_up r 4 0 h17)
    (cut8_4_z_9p r 4 h14)
    (cut8_10_z_up r 4 8 h18)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed25144 (r : Model) : Yes (asgn r) (seeds 25144) :=
  moveClause r 25144 (sparseMask 0x1c001fd052105ec0913094b098509910a4f0b750c8d30ab30b130c730c9322732f138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h16)
    (cut0_4_z_9s r 1 h10)
    (cut0_10_z_us r 1 4 h14)
    (cut0_1_z_10s r 1 h12)
    (cut9_0_z_up r 0 1 h17)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_1_z_10p r 0)
    (cut4_0_9_us r 1 h9)
    (cut4_9_z_us r 9 0 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_1_9_10s r h5)
    (cut10_0_z_up r 4 1)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_1_z_up r 4 10)
    (cut1_0_10_us r 1 h11)
    (cut1_9_10_us r 0 h8)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h13)

theorem seed25145 (r : Model) : Yes (asgn r) (seeds 25145) :=
  moveClause r 25145 (sparseMask 0x1c00311052105ec0913094b0985099d09d10b750c8d30ad30b330c730c9322932f138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_4_z_9s r 2 h10)
    (cut0_10_z_us r 2 4 h14)
    (cut0_2_z_10s r 2 h12)
    (cut9_0_z_up r 0 2 h17)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_2_z_10p r 0)
    (cut4_0_9_us r 2 h9)
    (cut4_9_z_us r 9 0 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_2_9_10s r h5)
    (cut10_0_z_up r 4 2)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h11)
    (cut2_9_10_us r 0 h8)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h13)

theorem seed25146 (r : Model) : Yes (asgn r) (seeds 25146) :=
  moveClause r 25146 (sparseMask 0x1c0041f052105ec0913094b098509a909e90b750c8d30af30b530c730c932ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h16)
    (cut0_4_z_9s r 3 h10)
    (cut0_10_z_us r 3 4 h14)
    (cut0_3_z_10s r 3 h12)
    (cut9_0_z_up r 0 3 h17)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_3_z_10p r 0)
    (cut4_0_9_us r 3 h9)
    (cut4_9_z_us r 9 0 h15)
    (cut4_10_9_us r 4 h7)
    (cut4_3_9_10s r h5)
    (cut10_0_z_up r 4 3)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_3_z_up r 4 10)
    (cut3_0_10_us r 3 h11)
    (cut3_9_10_us r 0 h8)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h13)

theorem seed25149 (r : Model) : Yes (asgn r) (seeds 25149) :=
  moveClause r 25149 (sparseMask 0x3301c0052105ec0621094b09bf0b750c8d30ff31073109310f32f133373339339b38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h14)
    (cut0_4_5_9s r h9)
    (cut0_10_5_us r 4 h12)
    (cut0_5_z_10s r 5 h13)
    (cut9_0_z_up r 0 5 h17)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_5_z_10p r 0)
    (cut4_0_9_5s r h8)
    (cut4_9_z_us r 9 0 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut10_0_z_up r 4 5)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_0_10_us r 5 h11)
    (cut5_9_10_us r 0 h7)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed25152 (r : Model) : Yes (asgn r) (seeds 25152) :=
  moveClause r 25152 (sparseMask 0x3d01c0052105ec06ff094b09c70b750c8d313f31473149314f32f133c533c7341138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h14)
    (cut0_4_6_9s r h9)
    (cut0_10_6_us r 4 h12)
    (cut0_6_z_10s r 6 h13)
    (cut9_0_z_up r 0 6 h17)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_6_z_10p r 0)
    (cut4_0_9_6s r h8)
    (cut4_9_z_us r 9 0 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_6_9_10s r h6)
    (cut10_0_z_up r 4 6)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_0_10_us r 6 h11)
    (cut6_9_10_us r 0 h7)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed25154 (r : Model) : Yes (asgn r) (seeds 25154) :=
  moveClause r 25154 (sparseMask 0x4701c0052105c205ec07c7094b096609cd0b750c8d317d31853187318d32f1342f343138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 9 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h12)
    (cut0_4_7_9s r h7)
    (cut0_10_7_us r 4 h10)
    (cut0_7_z_10s r 7 h11)
    (cut9_0_z_up r 0 7 h15)
    (cut9_4_z_up r 0 9 h17)
    (cut9_10_z_up r 0 4)
    (cut9_7_z_10p r 0)
    (cut4_0_9_7s r h6)
    (cut4_9_z_us r 9 0 h14)
    (cut4_10_9_us r 4 h8)
    (cut4_7_9_10s r h5)
    (cut10_0_z_up r 4 7)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_0_10_us r 7 h9)
    (cut7_9_10_up r 0 h18)
    (cut7_4_10_9p r h16)
    (cut7_10_z_us r 10 4 h13)

theorem seed25156 (r : Model) : Yes (asgn r) (seeds 25156) :=
  moveClause r 25156 (sparseMask 0x5101a601c0052105ec0879094b09d00b750c8d31b931bf31c132f1346b346d38e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7010 r) rfl
  let h7 := neg h (eq7009 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_4_8_9s r h7)
    (cut0_10_8_us r 4 h9)
    (cut0_8_z_10s r 8 h10)
    (cut9_0_z_up r 0 8 h14)
    (cut9_4_z_up r 0 9 h15)
    (cut9_10_z_up r 0 4)
    (cut9_8_z_10p r 0)
    (cut4_0_9_8s r h6)
    (cut4_9_z_us r 9 0 h12)
    (cut4_10_9_us r 4 h8)
    (cut4_8_9_10s r h5)
    (cut10_0_z_up r 4 8)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_0_10_up r 8 h13)
    (cut8_9_10_up r 0)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)

theorem seed25157 (r : Model) : Yes (asgn r) (seeds 25157) :=
  moveClause r 25157 (sparseMask 0x3d016d01c001df029902d4061b06d00703079e095709610a2b0c8d30e33101313f31d731db3377337933d533d734a334a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7038 r) rfl
  let h6 := neg h (eq7037 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 5 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_6_us r 0 h13)
    (cut0_5_6_9s r h8)
    (cut0_1_6_5s r h6)
    (cut0_6_z_us r 6 1 h18)
    (cut9_0_z_up r 0 6 h21)
    (cut9_5_z_up r 0 9 h23)
    (cut9_1_z_up r 0 5 h22)
    (cut9_6_z_up r 0 1 h24)
    (cut5_0_9_6s r h7)
    (cut5_9_z_us r 9 0 h17)
    (cut5_1_9_us r 5 h11)
    (cut5_6_9_us r 1 h10)
    (cut1_0_5_6s r h5)
    (cut1_9_5_us r 0 h14)
    (cut1_5_z_9s r 5 h12)
    (cut1_6_5_us r 1 h15)
    (cut6_0_z_us r 1 6 h20)
    (cut6_9_z_us r 1 0 h16)
    (cut6_5_z_9s r 1 h9)
    (cut6_1_z_us r 1 5 h19)

theorem seed25158 (r : Model) : Yes (asgn r) (seeds 25158) :=
  moveClause r 25158 (sparseMask 0x6901c0020102d402f303e2061b06d00913092109570a4f0a5f0c8d3071307730fd3103310531d731d931db31dd322b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6722 r) rfl
  let h6 := neg h (eq6721 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h18)
    (cut0_5_z_9s r 1 h13)
    (cut0_2_z_5s r 1 h15)
    (cut0_1_z_us r 1 2 h19)
    (cut9_0_z_up r 0 1 h21)
    (cut9_5_z_up r 0 9 h24)
    (cut9_2_z_up r 0 5 h23)
    (cut9_1_z_up r 0 2 h22)
    (cut5_0_9_us r 1 h11)
    (cut5_9_z_us r 9 0 h16)
    (cut5_2_9_us r 5 h7)
    (cut5_1_9_us r 2 h8)
    (cut2_0_5_us r 1 h14)
    (cut2_9_5_us r 0 h12)
    (cut2_5_z_9s r 5 h9)
    (cut2_1_5_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_9_z_us r 2 0 h17)
    (cut1_5_z_9s r 2 h10)
    (cut1_2_z_5s r 2 h6)

theorem seed25159 (r : Model) : Yes (asgn r) (seeds 25159) :=
  moveClause r 25159 (sparseMask 0xdd01c002f303e2042304ea061b06d00913093d095709e90a6d0c8d3071307730d130d530fd3103310531d931dd32873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6574 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 3 0 h18)
    (cut0_5_z_9s r 3 h11)
    (cut0_2_z_5s r 3 h15)
    (cut0_3_z_us r 3 2 h19)
    (cut9_0_z_up r 0 3 h21)
    (cut9_5_z_up r 0 9 h24)
    (cut9_2_z_up r 0 5 h22)
    (cut9_3_z_up r 0 2 h23)
    (cut5_0_9_us r 3 h9)
    (cut5_9_z_us r 9 0 h16)
    (cut5_2_9_us r 5 h7)
    (cut5_3_9_us r 2 h5)
    (cut2_0_5_us r 3 h14)
    (cut2_9_5_us r 0 h10)
    (cut2_5_z_9s r 5 h8)
    (cut2_3_5_us r 2 h13)
    (cut3_0_z_us r 2 3 h20)
    (cut3_9_z_us r 2 0 h17)
    (cut3_5_z_9s r 2 h6)
    (cut3_2_z_5s r 2 h12)

theorem seed25160 (r : Model) : Yes (asgn r) (seeds 25160) :=
  moveClause r 25160 (sparseMask 0x3d016d01c002f303a703e2061b06d00703079e095709610a970c8d30e53103313f31d931dd330333053377337933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6830 r) rfl
  let h10 := neg h (eq6829 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 5 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_6_us r 0 h13)
    (cut0_5_6_9s r h6)
    (cut0_2_6_5s r h10)
    (cut0_6_z_us r 6 2 h18)
    (cut9_0_z_up r 0 6 h21)
    (cut9_5_z_up r 0 9 h23)
    (cut9_2_z_up r 0 5 h22)
    (cut9_6_z_up r 0 2 h24)
    (cut5_0_9_6s r h5)
    (cut5_9_z_us r 9 0 h17)
    (cut5_2_9_us r 5 h11)
    (cut5_6_9_us r 2 h8)
    (cut2_0_5_6s r h9)
    (cut2_9_5_us r 0 h14)
    (cut2_5_z_9s r 5 h12)
    (cut2_6_5_us r 2 h15)
    (cut6_0_z_us r 2 6 h20)
    (cut6_9_z_us r 2 0 h16)
    (cut6_5_z_9s r 2 h7)
    (cut6_2_z_us r 2 5 h19)

theorem seed25161 (r : Model) : Yes (asgn r) (seeds 25161) :=
  moveClause r 25161 (sparseMask 0x25013d02f303e206d0095709850ab30c8d3103310d31d931dd31f333133315338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6838 r) rfl
  let h9 := neg h (eq6837 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 9 5 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_5_10_9s r h6)
    (cut0_2_10_5s r h9)
    (cut0_10_z_us r 10 2 h15)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h18)
    (cut9_2_z_up r 0 5 h17)
    (cut9_10_z_up r 0 2)
    (cut5_0_9_10s r h5)
    (cut5_9_z_us r 9 0 h16)
    (cut5_2_9_us r 5 h11)
    (cut5_10_9_us r 2 h7)
    (cut2_0_5_10s r h8)
    (cut2_9_5_us r 0 h14)
    (cut2_5_z_9s r 5 h12)
    (cut2_10_5_us r 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_5_z_up r 2 9)
    (cut10_2_z_up r 2 5)

theorem seed25162 (r : Model) : Yes (asgn r) (seeds 25162) :=
  moveClause r 25162 (sparseMask 0x6901c0020102d4040104ea061b06d00913092109570a4f0ac30c8d3073307930cf30d330fd310531d731db323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h18)
    (cut0_5_z_9s r 1 h11)
    (cut0_3_z_5s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut9_0_z_up r 0 1 h21)
    (cut9_5_z_up r 0 9 h24)
    (cut9_3_z_up r 0 5 h23)
    (cut9_1_z_up r 0 3 h22)
    (cut5_0_9_us r 1 h10)
    (cut5_9_z_us r 9 0 h16)
    (cut5_3_9_us r 5 h5)
    (cut5_1_9_us r 3 h8)
    (cut3_0_5_us r 1 h14)
    (cut3_9_5_us r 0 h7)
    (cut3_5_z_9s r 5 h6)
    (cut3_1_5_us r 3 h12)
    (cut1_0_z_us r 3 1 h20)
    (cut1_9_z_us r 3 0 h17)
    (cut1_5_z_9s r 3 h9)
    (cut1_3_z_5s r 3 h13)

theorem seed25163 (r : Model) : Yes (asgn r) (seeds 25163) :=
  moveClause r 25163 (sparseMask 0xa301c0031503e2040104ea061b06d00913092f095709d10ad10c8d3073307930d130d530fd310531d931dd323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_5_z_9s r 2 h11)
    (cut0_3_z_5s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut9_0_z_up r 0 2 h21)
    (cut9_5_z_up r 0 9 h24)
    (cut9_3_z_up r 0 5 h23)
    (cut9_2_z_up r 0 3 h22)
    (cut5_0_9_us r 2 h10)
    (cut5_9_z_us r 9 0 h16)
    (cut5_3_9_us r 5 h5)
    (cut5_2_9_us r 3 h8)
    (cut3_0_5_us r 2 h14)
    (cut3_9_5_us r 0 h7)
    (cut3_5_z_9s r 5 h6)
    (cut3_2_5_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_9_z_us r 3 0 h17)
    (cut2_5_z_9s r 3 h9)
    (cut2_3_z_5s r 3 h13)

theorem seed25164 (r : Model) : Yes (asgn r) (seeds 25164) :=
  moveClause r 25164 (sparseMask 0x65040104ea061b06d0095709850b150c8d31f33239323b3287328933273329338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6848 r) rfl
  let h9 := neg h (eq6847 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h14)
    (cut0_5_10_9s r h6)
    (cut0_3_10_5s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h18)
    (cut9_3_z_up r 0 5 h17)
    (cut9_10_z_up r 0 3)
    (cut5_0_9_10s r h5)
    (cut5_9_z_us r 9 0 h16)
    (cut5_3_9_us r 5 h10)
    (cut5_10_9_us r 3 h7)
    (cut3_0_5_10s r h8)
    (cut3_9_5_us r 0 h13)
    (cut3_5_z_9s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_5_z_up r 3 9)
    (cut10_3_z_up r 3 5)

theorem seed25165 (r : Model) : Yes (asgn r) (seeds 25165) :=
  moveClause r 25165 (sparseMask 0x16d01c002f903a703e2061b06d006e7079e09130957096109d10c8d307d308330e130e530fd3105314333773379367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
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
  fiveTest r.q 0 9 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_5_z_9s r 2 h11)
    (cut0_6_z_5s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut9_0_z_up r 0 2 h21)
    (cut9_5_z_up r 0 9 h23)
    (cut9_6_z_up r 0 5 h24)
    (cut9_2_z_up r 0 6 h22)
    (cut5_0_9_us r 2 h10)
    (cut5_9_z_us r 9 0 h17)
    (cut5_6_9_us r 5 h8)
    (cut5_2_9_6s r h5)
    (cut6_0_z_us r 5 2 h20)
    (cut6_9_z_us r 5 0 h16)
    (cut6_5_z_9s r 5 h7)
    (cut6_2_z_us r 5 6 h19)
    (cut2_0_6_us r 2 h14)
    (cut2_9_6_us r 0 h9)
    (cut2_5_6_9s r h6)
    (cut2_6_z_5s r 6 h12)

theorem seed25166 (r : Model) : Yes (asgn r) (seeds 25166) :=
  moveClause r 25166 (sparseMask 0x18f01c002ff03bd03e2061b06d007b1085609130957096909d10c8d3089308f30eb30ef30fd31053181337d337f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_5_z_9s r 2 h11)
    (cut0_7_z_5s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut9_0_z_up r 0 2 h21)
    (cut9_5_z_up r 0 9 h23)
    (cut9_7_z_up r 0 5 h24)
    (cut9_2_z_up r 0 7 h22)
    (cut5_0_9_us r 2 h10)
    (cut5_9_z_us r 9 0 h17)
    (cut5_7_9_us r 5 h8)
    (cut5_2_9_7s r h5)
    (cut7_0_z_us r 5 2 h20)
    (cut7_9_z_us r 5 0 h16)
    (cut7_5_z_9s r 5 h7)
    (cut7_2_z_us r 5 7 h19)
    (cut2_0_7_us r 2 h14)
    (cut2_9_7_us r 0 h9)
    (cut2_5_7_9s r h6)
    (cut2_7_z_5s r 7 h12)

theorem seed25167 (r : Model) : Yes (asgn r) (seeds 25167) :=
  moveClause r 25167 (sparseMask 0x18f01c0040d04c504ea061b06d007b1085609130957096909e90c8d308b309130eb30fd310532353263337d337f37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h18)
    (cut0_5_z_9s r 3 h12)
    (cut0_7_z_5s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut9_0_z_up r 0 3 h21)
    (cut9_5_z_up r 0 9 h23)
    (cut9_7_z_up r 0 5 h24)
    (cut9_3_z_up r 0 7 h22)
    (cut5_0_9_us r 3 h11)
    (cut5_9_z_us r 9 0 h17)
    (cut5_7_9_us r 5 h8)
    (cut5_3_9_7s r h5)
    (cut7_0_z_us r 5 3 h20)
    (cut7_9_z_us r 5 0 h16)
    (cut7_5_z_9s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut3_0_7_us r 3 h14)
    (cut3_9_7_us r 0 h9)
    (cut3_5_7_9s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed25168 (r : Model) : Yes (asgn r) (seeds 25168) :=
  moveClause r 25168 (sparseMask 0x5101ab01c0061b06c006d007b1084b0856086d08ef08f609570969096e0c8d3173317931b93355337d337f3473347537f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6870 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_5_8_9s r h7)
    (cut0_7_8_5s r h10)
    (cut0_8_z_7s r 8 h13)
    (cut9_0_z_up r 0 8 h19)
    (cut9_5_z_up r 0 9 h21)
    (cut9_7_z_up r 0 5 h22)
    (cut9_8_z_up r 0 7 h23)
    (cut5_0_9_8s r h6)
    (cut5_9_z_us r 9 0 h15)
    (cut5_7_9_us r 5 h9)
    (cut5_8_9_7s r h5)
    (cut7_0_z_8s r 5 h12)
    (cut7_9_z_us r 5 0 h14)
    (cut7_5_z_9s r 5 h8)
    (cut7_8_z_us r 5 7 h16)
    (cut8_0_z_us r 7 8 h18)
    (cut8_9_z_up r 7 0 h24)
    (cut8_5_z_9p r 7 h20)
    (cut8_7_z_us r 7 5 h17)

theorem seed25169 (r : Model) : Yes (asgn r) (seeds 25169) :=
  moveClause r 25169 (sparseMask 0x65061b06d007b1085609570969097909cd0c8d3187318d31f3335d337d337f3497349937f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6874 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6639 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_5_10_9s r h7)
    (cut0_7_10_5s r h10)
    (cut0_10_z_7s r 10 h13)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h17)
    (cut9_7_z_up r 0 5 h18)
    (cut9_10_z_up r 0 7)
    (cut5_0_9_10s r h6)
    (cut5_9_z_us r 9 0 h16)
    (cut5_7_9_us r 5 h9)
    (cut5_10_9_7s r h5)
    (cut7_0_z_10s r 5 h12)
    (cut7_9_z_us r 5 0 h15)
    (cut7_5_z_9s r 5 h8)
    (cut7_10_z_us r 5 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed25170 (r : Model) : Yes (asgn r) (seeds 25170) :=
  moveClause r 25170 (sparseMask 0x25013d06d007b1085609570969097909cd0c8d3187318d31f3335d337d337f3497349937f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6874 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6639 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 9 5 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_5_10_9s r h7)
    (cut0_7_10_5s r h10)
    (cut0_10_z_7s r 10 h13)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h17)
    (cut9_7_z_up r 0 5 h18)
    (cut9_10_z_up r 0 7)
    (cut5_0_9_10s r h6)
    (cut5_9_z_us r 9 0 h16)
    (cut5_7_9_us r 5 h9)
    (cut5_10_9_7s r h5)
    (cut7_0_z_10s r 5 h12)
    (cut7_9_z_us r 5 0 h15)
    (cut7_5_z_9s r 5 h8)
    (cut7_10_z_us r 5 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed25171 (r : Model) : Yes (asgn r) (seeds 25171) :=
  moveClause r 25171 (sparseMask 0x1ab01c0041304d904ea061b06c006d0086508f609130957096e09e90c8d3097309d30f530fd31053237327b3383385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h16)
    (cut0_5_z_9s r 3 h11)
    (cut0_8_z_5s r 3 h12)
    (cut0_3_z_8s r 3 h14)
    (cut9_0_z_up r 0 3 h19)
    (cut9_5_z_up r 0 9 h22)
    (cut9_8_z_up r 0 5 h23)
    (cut9_3_z_up r 0 8 h20)
    (cut5_0_9_us r 3 h10)
    (cut5_9_z_us r 9 0 h15)
    (cut5_8_9_us r 5 h7)
    (cut5_3_9_8s r h5)
    (cut8_0_z_us r 5 3 h18)
    (cut8_9_z_up r 5 0 h24)
    (cut8_5_z_9p r 5 h21)
    (cut8_3_z_us r 5 8 h17)
    (cut3_0_8_us r 3 h13)
    (cut3_9_8_us r 0 h8)
    (cut3_5_8_9s r h6)
    (cut3_8_z_5s r 8 h9)

theorem seed25172 (r : Model) : Yes (asgn r) (seeds 25172) :=
  moveClause r 25172 (sparseMask 0x3d01ab01c0061b06c006d006f30791079e086508e308f60957096e0c8d3133313b313f3361338333d533d733f1388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6935 r) rfl
  let h9 := neg h (eq6934 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h12)
    (cut0_5_6_9s r h9)
    (cut0_8_6_5s r h11)
    (cut0_6_z_8s r 6 h14)
    (cut9_0_z_up r 0 6 h19)
    (cut9_5_z_up r 0 9 h21)
    (cut9_8_z_up r 0 5 h23)
    (cut9_6_z_up r 0 8 h22)
    (cut5_0_9_6s r h8)
    (cut5_9_z_us r 9 0 h15)
    (cut5_8_9_us r 5 h10)
    (cut5_6_9_8s r h6)
    (cut8_0_z_us r 5 6 h18)
    (cut8_9_z_up r 5 0 h24)
    (cut8_5_z_9p r 5 h20)
    (cut8_6_z_us r 5 8 h17)
    (cut6_0_8_us r 6 h13)
    (cut6_9_8_us r 0 h7)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed25173 (r : Model) : Yes (asgn r) (seeds 25173) :=
  moveClause r 25173 (sparseMask 0x4701ab01c0061b06ae06c006d007bb084b0856086508ef08f609570968096e0c8d31713179317d33673383343b343d3893) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6879 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1197 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h10)
    (cut0_5_7_9s r h7)
    (cut0_8_7_5s r h9)
    (cut0_7_z_8s r 7 h12)
    (cut9_0_z_up r 0 7 h17)
    (cut9_5_z_up r 0 9 h20)
    (cut9_8_z_up r 0 5 h22)
    (cut9_7_z_up r 0 8 h21)
    (cut5_0_9_7s r h6)
    (cut5_9_z_us r 9 0 h13)
    (cut5_8_9_us r 5 h8)
    (cut5_7_9_8s r h5)
    (cut8_0_z_us r 5 7 h16)
    (cut8_9_z_up r 5 0 h24)
    (cut8_5_z_9p r 5 h19)
    (cut8_7_z_us r 5 8 h15)
    (cut7_0_8_us r 7 h11)
    (cut7_9_8_up r 0 h23)
    (cut7_5_8_9p r h18)
    (cut7_8_z_us r 8 5 h14)

theorem seed25174 (r : Model) : Yes (asgn r) (seeds 25174) :=
  moveClause r 25174 (sparseMask 0x6501a6061b06c006d0086508f60957096e097d09d00c8d31c131f333713383349734993895) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7032 r) rfl
  let h7 := neg h (eq7031 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6884 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_5_10_9s r h7)
    (cut0_8_10_5s r h9)
    (cut0_10_z_8s r 10 h11)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h15)
    (cut9_8_z_up r 0 5 h16)
    (cut9_10_z_up r 0 8)
    (cut5_0_9_10s r h6)
    (cut5_9_z_us r 9 0 h12)
    (cut5_8_9_us r 5 h8)
    (cut5_10_9_8s r h5)
    (cut8_0_z_10p r 5 h13)
    (cut8_9_z_up r 5 0 h17)
    (cut8_5_z_9p r 5 h14)
    (cut8_10_z_up r 5 8 h18)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)

theorem seed25175 (r : Model) : Yes (asgn r) (seeds 25175) :=
  moveClause r 25175 (sparseMask 0x1c00311061b06d009130957097109d10c8d30ad30b330fd31053109310d3229338738bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_5_z_9s r 2 h12)
    (cut0_10_z_5s r 2 h10)
    (cut0_2_z_10s r 2 h14)
    (cut9_0_z_up r 0 2 h17)
    (cut9_5_z_up r 0 9 h18)
    (cut9_10_z_up r 0 5)
    (cut9_2_z_10p r 0)
    (cut5_0_9_us r 2 h11)
    (cut5_9_z_us r 9 0 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_2_9_10s r h5)
    (cut10_0_z_up r 5 2)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)
    (cut10_2_z_up r 5 10)
    (cut2_0_10_us r 2 h13)
    (cut2_9_10_us r 0 h8)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h9)

theorem seed25176 (r : Model) : Yes (asgn r) (seeds 25176) :=
  moveClause r 25176 (sparseMask 0x1c0041f061b06d009130957097109e90c8d30af30b530fd31053109323b32ad338738cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h16)
    (cut0_5_z_9s r 3 h12)
    (cut0_10_z_5s r 3 h10)
    (cut0_3_z_10s r 3 h14)
    (cut9_0_z_up r 0 3 h17)
    (cut9_5_z_up r 0 9 h18)
    (cut9_10_z_up r 0 5)
    (cut9_3_z_10p r 0)
    (cut5_0_9_us r 3 h11)
    (cut5_9_z_us r 9 0 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_3_9_10s r h5)
    (cut10_0_z_up r 5 3)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)
    (cut10_3_z_up r 5 10)
    (cut3_0_10_us r 3 h13)
    (cut3_9_10_us r 0 h8)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h9)

theorem seed25177 (r : Model) : Yes (asgn r) (seeds 25177) :=
  moveClause r 25177 (sparseMask 0x1c00527061b06d009130957097109fd0c8d30cb30cd30fd3105310932b73301338738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h16)
    (cut0_5_z_9s r 4 h12)
    (cut0_10_z_5s r 4 h10)
    (cut0_4_z_10s r 4 h14)
    (cut9_0_z_up r 0 4 h17)
    (cut9_5_z_up r 0 9 h18)
    (cut9_10_z_up r 0 5)
    (cut9_4_z_10p r 0)
    (cut5_0_9_us r 4 h11)
    (cut5_9_z_us r 9 0 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_4_9_10s r h5)
    (cut10_0_z_up r 5 4)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)
    (cut10_4_z_up r 5 10)
    (cut4_0_10_us r 4 h13)
    (cut4_9_10_us r 0 h8)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h9)

theorem seed25180 (r : Model) : Yes (asgn r) (seeds 25180) :=
  moveClause r 25180 (sparseMask 0x3d01c0061b06d006ff0957097109c70c8d313f3147314f3387338933d533d7341138e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6935 r) rfl
  let h9 := neg h (eq6934 r) rfl
  let h10 := neg h (eq6896 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h14)
    (cut0_5_6_9s r h9)
    (cut0_10_6_5s r h10)
    (cut0_6_z_10s r 6 h13)
    (cut9_0_z_up r 0 6 h17)
    (cut9_5_z_up r 0 9 h18)
    (cut9_10_z_up r 0 5)
    (cut9_6_z_10p r 0)
    (cut5_0_9_6s r h8)
    (cut5_9_z_us r 9 0 h16)
    (cut5_10_9_us r 5 h11)
    (cut5_6_9_10s r h6)
    (cut10_0_z_up r 5 6)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut6_0_10_us r 6 h12)
    (cut6_9_10_us r 0 h7)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)

theorem seed25183 (r : Model) : Yes (asgn r) (seeds 25183) :=
  moveClause r 25183 (sparseMask 0x5101a601c0061b06d008790957097109d00c8d31b931bf338733953473347538ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6902 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_5_8_9s r h7)
    (cut0_10_8_5s r h8)
    (cut0_8_z_10s r 8 h10)
    (cut9_0_z_up r 0 8 h14)
    (cut9_5_z_up r 0 9 h15)
    (cut9_10_z_up r 0 5)
    (cut9_8_z_10p r 0)
    (cut5_0_9_8s r h6)
    (cut5_9_z_us r 9 0 h12)
    (cut5_10_9_us r 5 h9)
    (cut5_8_9_10s r h5)
    (cut10_0_z_up r 5 8)
    (cut10_9_z_up r 5 0)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h13)
    (cut8_9_10_up r 0)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)

theorem seed25184 (r : Model) : Yes (asgn r) (seeds 25184) :=
  moveClause r 25184 (sparseMask 0xdd01c001e502d4042304ea06f9079e0913093d096109e909f90c8d307b308131113115313d3141314531df31e3328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 3 0 h18)
    (cut0_6_z_9s r 3 h11)
    (cut0_1_z_6s r 3 h15)
    (cut0_3_z_us r 3 1 h19)
    (cut9_0_z_up r 0 3 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_1_z_up r 0 6 h22)
    (cut9_3_z_up r 0 1 h23)
    (cut6_0_9_us r 3 h9)
    (cut6_9_z_us r 9 0 h16)
    (cut6_1_9_us r 6 h7)
    (cut6_3_9_us r 1 h5)
    (cut1_0_6_us r 3 h14)
    (cut1_9_6_us r 0 h10)
    (cut1_6_z_9s r 6 h8)
    (cut1_3_6_us r 1 h13)
    (cut3_0_z_us r 1 3 h20)
    (cut3_9_z_us r 1 0 h17)
    (cut3_6_z_9s r 1 h6)
    (cut3_1_z_6s r 1 h12)

theorem seed25185 (r : Model) : Yes (asgn r) (seeds 25185) :=
  moveClause r 25185 (sparseMask 0xdd01c002f903e2042304ea06f9079e0913093d096109e90a6d0c8d307d308331133117313d3143314531e131e5328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6686 r) rfl
  let h8 := neg h (eq6684 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 3 0 h18)
    (cut0_6_z_9s r 3 h11)
    (cut0_2_z_6s r 3 h15)
    (cut0_3_z_us r 3 2 h19)
    (cut9_0_z_up r 0 3 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_2_z_up r 0 6 h22)
    (cut9_3_z_up r 0 2 h23)
    (cut6_0_9_us r 3 h9)
    (cut6_9_z_us r 9 0 h16)
    (cut6_2_9_us r 6 h7)
    (cut6_3_9_us r 2 h5)
    (cut2_0_6_us r 3 h14)
    (cut2_9_6_us r 0 h10)
    (cut2_6_z_9s r 6 h8)
    (cut2_3_6_us r 2 h13)
    (cut3_0_z_us r 2 3 h20)
    (cut3_9_z_us r 2 0 h17)
    (cut3_6_z_9s r 2 h6)
    (cut3_2_z_6s r 2 h12)

theorem seed25186 (r : Model) : Yes (asgn r) (seeds 25186) :=
  moveClause r 25186 (sparseMask 0x5101ab01c002f903d103e206f90790079e087d08f60961096e0aa90c8d3139314331b931e131e533a133a333ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6909 r) rfl
  let h9 := neg h (eq6908 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h12)
    (cut0_6_8_9s r h6)
    (cut0_2_8_6s r h9)
    (cut0_8_z_us r 8 2 h16)
    (cut9_0_z_up r 0 8 h19)
    (cut9_6_z_up r 0 9 h22)
    (cut9_2_z_up r 0 6 h20)
    (cut9_8_z_up r 0 2 h23)
    (cut6_0_9_8s r h5)
    (cut6_9_z_us r 9 0 h15)
    (cut6_2_9_us r 6 h10)
    (cut6_8_9_us r 2 h7)
    (cut2_0_6_8s r h8)
    (cut2_9_6_us r 0 h13)
    (cut2_6_z_9s r 6 h11)
    (cut2_8_6_us r 2 h14)
    (cut8_0_z_us r 2 8 h18)
    (cut8_9_z_up r 2 0 h24)
    (cut8_6_z_9p r 2 h21)
    (cut8_2_z_us r 2 6 h17)

theorem seed25187 (r : Model) : Yes (asgn r) (seeds 25187) :=
  moveClause r 25187 (sparseMask 0x25016502f903e2079e096109850ab30c8d3143314d31e131e531f333a933ab3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6913 r) rfl
  let h9 := neg h (eq6912 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 9 6 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_6_10_9s r h6)
    (cut0_2_10_6s r h9)
    (cut0_10_z_us r 10 2 h15)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h18)
    (cut9_2_z_up r 0 6 h17)
    (cut9_10_z_up r 0 2)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h16)
    (cut6_2_9_us r 6 h11)
    (cut6_10_9_us r 2 h7)
    (cut2_0_6_10s r h8)
    (cut2_9_6_us r 0 h14)
    (cut2_6_z_9s r 6 h12)
    (cut2_10_6_us r 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_6_z_up r 2 9)
    (cut10_2_z_up r 2 6)

theorem seed25188 (r : Model) : Yes (asgn r) (seeds 25188) :=
  moveClause r 25188 (sparseMask 0x6901c0020102d4040704ea06f9079e0913092109610a4f0ac30c8d307f308531113115313d314531df31e3324d328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h18)
    (cut0_6_z_9s r 1 h11)
    (cut0_3_z_6s r 1 h15)
    (cut0_1_z_us r 1 3 h19)
    (cut9_0_z_up r 0 1 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_3_z_up r 0 6 h23)
    (cut9_1_z_up r 0 3 h22)
    (cut6_0_9_us r 1 h10)
    (cut6_9_z_us r 9 0 h16)
    (cut6_3_9_us r 6 h5)
    (cut6_1_9_us r 3 h8)
    (cut3_0_6_us r 1 h14)
    (cut3_9_6_us r 0 h7)
    (cut3_6_z_9s r 6 h6)
    (cut3_1_6_us r 3 h12)
    (cut1_0_z_us r 3 1 h20)
    (cut1_9_z_us r 3 0 h17)
    (cut1_6_z_9s r 3 h9)
    (cut1_3_z_6s r 3 h13)

theorem seed25189 (r : Model) : Yes (asgn r) (seeds 25189) :=
  moveClause r 25189 (sparseMask 0xa301c0031503e2040704ea06f9079e0913092f096109d10ad10c8d307f308531133117313d314531e131e5324d328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_6_z_9s r 2 h11)
    (cut0_3_z_6s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut9_0_z_up r 0 2 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_3_z_up r 0 6 h23)
    (cut9_2_z_up r 0 3 h22)
    (cut6_0_9_us r 2 h10)
    (cut6_9_z_us r 9 0 h16)
    (cut6_3_9_us r 6 h5)
    (cut6_2_9_us r 3 h8)
    (cut3_0_6_us r 2 h14)
    (cut3_9_6_us r 0 h7)
    (cut3_6_z_9s r 6 h6)
    (cut3_2_6_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_9_z_us r 3 0 h17)
    (cut2_6_z_9s r 3 h9)
    (cut2_3_z_6s r 3 h13)

theorem seed25190 (r : Model) : Yes (asgn r) (seeds 25190) :=
  moveClause r 25190 (sparseMask 0x65040704ea06f9079e096109850b150c8d31f3324d324f328b328d33b933bb3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6921 r) rfl
  let h9 := neg h (eq6920 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h14)
    (cut0_6_10_9s r h6)
    (cut0_3_10_6s r h9)
    (cut0_10_z_us r 10 3 h15)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h18)
    (cut9_3_z_up r 0 6 h17)
    (cut9_10_z_up r 0 3)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h16)
    (cut6_3_9_us r 6 h10)
    (cut6_10_9_us r 3 h7)
    (cut3_0_6_10s r h8)
    (cut3_9_6_us r 0 h13)
    (cut3_6_z_9s r 6 h11)
    (cut3_10_6_us r 3 h12)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)

theorem seed25191 (r : Model) : Yes (asgn r) (seeds 25191) :=
  moveClause r 25191 (sparseMask 0x6901c0020102d4050f05ec06f9079e0913092109610a4f0b250c8d30bb30bd3119311d313d314531df31e332c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h18)
    (cut0_6_z_9s r 1 h11)
    (cut0_4_z_6s r 1 h15)
    (cut0_1_z_us r 1 4 h19)
    (cut9_0_z_up r 0 1 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_4_z_up r 0 6 h23)
    (cut9_1_z_up r 0 4 h22)
    (cut6_0_9_us r 1 h10)
    (cut6_9_z_us r 9 0 h16)
    (cut6_4_9_us r 6 h5)
    (cut6_1_9_us r 4 h8)
    (cut4_0_6_us r 1 h14)
    (cut4_9_6_us r 0 h7)
    (cut4_6_z_9s r 6 h6)
    (cut4_1_6_us r 4 h12)
    (cut1_0_z_us r 4 1 h20)
    (cut1_9_z_us r 4 0 h17)
    (cut1_6_z_9s r 4 h9)
    (cut1_4_z_6s r 4 h13)

theorem seed25192 (r : Model) : Yes (asgn r) (seeds 25192) :=
  moveClause r 25192 (sparseMask 0x250165050f05ec079e096109850b750c8d31f332c132c332e732e933c933cb3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6929 r) rfl
  let h9 := neg h (eq6928 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 9 6 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h14)
    (cut0_6_10_9s r h6)
    (cut0_4_10_6s r h9)
    (cut0_10_z_us r 10 4 h15)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h18)
    (cut9_4_z_up r 0 6 h17)
    (cut9_10_z_up r 0 4)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h16)
    (cut6_4_9_us r 6 h10)
    (cut6_10_9_us r 4 h7)
    (cut4_0_6_10s r h8)
    (cut4_9_6_us r 0 h13)
    (cut4_6_z_9s r 6 h11)
    (cut4_10_6_us r 4 h12)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_6_z_up r 4 9)
    (cut10_4_z_up r 4 6)

theorem seed25193 (r : Model) : Yes (asgn r) (seeds 25193) :=
  moveClause r 25193 (sparseMask 0x1c002f303e2060906d006f9079e0913096109d10c8d3071307730df30e7310331233127313d314531e5334933773379357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h20)
    (cut0_6_z_9s r 2 h11)
    (cut0_5_z_6s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut9_0_z_up r 0 2 h21)
    (cut9_6_z_up r 0 9 h24)
    (cut9_5_z_up r 0 6 h23)
    (cut9_2_z_up r 0 5 h22)
    (cut6_0_9_us r 2 h10)
    (cut6_9_z_us r 9 0 h19)
    (cut6_5_9_us r 6 h6)
    (cut6_2_9_us r 5 h9)
    (cut5_0_6_us r 2 h15)
    (cut5_9_6_us r 0 h8)
    (cut5_6_z_9s r 6 h7)
    (cut5_2_6_us r 5 h12)
    (cut2_0_5_us r 2 h17)
    (cut2_9_5_us r 0 h14)
    (cut2_6_5_9s r h5)
    (cut2_5_z_6s r 5 h13)

theorem seed25194 (r : Model) : Yes (asgn r) (seeds 25194) :=
  moveClause r 25194 (sparseMask 0x5101ab01c0060906c106d006f90790079e086508f60961096e0c8d30f531b9334533493377337933d133d333ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6933 r) rfl
  let h9 := neg h (eq6932 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6566 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h14)
    (cut0_6_8_9s r h6)
    (cut0_5_8_6s r h9)
    (cut0_8_z_5s r 8 h15)
    (cut9_0_z_up r 0 8 h19)
    (cut9_6_z_up r 0 9 h22)
    (cut9_5_z_up r 0 6 h20)
    (cut9_8_z_up r 0 5 h23)
    (cut6_0_9_8s r h5)
    (cut6_9_z_us r 9 0 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_8_9_us r 5 h7)
    (cut5_0_6_8s r h8)
    (cut5_9_6_us r 0 h12)
    (cut5_6_z_9s r 6 h11)
    (cut5_8_6_us r 5 h13)
    (cut8_0_z_us r 5 8 h18)
    (cut8_9_z_up r 5 0 h24)
    (cut8_6_z_9p r 5 h21)
    (cut8_5_z_us r 5 6 h17)

theorem seed25195 (r : Model) : Yes (asgn r) (seeds 25195) :=
  moveClause r 25195 (sparseMask 0x18f01c0051505c705ec06f9079e07b5085609130961096909fd0c8d30bf30c1312b313d314532bd32cf33f933fb37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h18)
    (cut0_6_z_9s r 4 h12)
    (cut0_7_z_6s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut9_0_z_up r 0 4 h21)
    (cut9_6_z_up r 0 9 h23)
    (cut9_7_z_up r 0 6 h24)
    (cut9_4_z_up r 0 7 h22)
    (cut6_0_9_us r 4 h11)
    (cut6_9_z_us r 9 0 h17)
    (cut6_7_9_us r 6 h8)
    (cut6_4_9_7s r h5)
    (cut7_0_z_us r 6 4 h20)
    (cut7_9_z_us r 6 0 h16)
    (cut7_6_z_9s r 6 h7)
    (cut7_4_z_us r 6 7 h19)
    (cut4_0_7_us r 4 h14)
    (cut4_9_7_us r 0 h9)
    (cut4_6_7_9s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed25196 (r : Model) : Yes (asgn r) (seeds 25196) :=
  moveClause r 25196 (sparseMask 0x6506f9079e07b5085609610969097909c409cd0c8d3187318d31f333e533f933fb349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6942 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1251 r) rfl
  fiveTest r.q 0 9 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_6_10_9s r h6)
    (cut0_7_10_6s r h9)
    (cut0_10_z_7s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h16)
    (cut9_7_z_up r 0 6 h17)
    (cut9_10_z_up r 0 7)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h15)
    (cut6_7_9_us r 6 h8)
    (cut6_10_9_7p r h18)
    (cut7_0_z_10s r 6 h11)
    (cut7_9_z_us r 6 0 h14)
    (cut7_6_z_9s r 6 h7)
    (cut7_10_z_us r 6 7 h13)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed25197 (r : Model) : Yes (asgn r) (seeds 25197) :=
  moveClause r 25197 (sparseMask 0x1ab01c001f102c302d406f90790079e086908f609130961096e0a4f0c8d3093309931353137313d314531bb33ff380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6602 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h16)
    (cut0_6_z_9s r 1 h10)
    (cut0_8_z_6s r 1 h12)
    (cut0_1_z_8s r 1 h14)
    (cut9_0_z_up r 0 1 h19)
    (cut9_6_z_up r 0 9 h22)
    (cut9_8_z_up r 0 6 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut6_0_9_us r 1 h9)
    (cut6_9_z_us r 9 0 h15)
    (cut6_8_9_us r 6 h7)
    (cut6_1_9_8s r h5)
    (cut8_0_z_us r 6 1 h18)
    (cut8_9_z_up r 6 0 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_1_z_us r 6 8 h17)
    (cut1_0_8_us r 1 h13)
    (cut1_9_8_us r 0 h8)
    (cut1_6_8_9s r h6)
    (cut1_8_z_6s r 8 h11)

theorem seed25198 (r : Model) : Yes (asgn r) (seeds 25198) :=
  moveClause r 25198 (sparseMask 0x1ab01c0051b05db05ec06f90790079e086908f609130961096e09fd0c8d30c330c53135313d314532bf32df33ff387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h16)
    (cut0_6_z_9s r 4 h11)
    (cut0_8_z_6s r 4 h12)
    (cut0_4_z_8s r 4 h14)
    (cut9_0_z_up r 0 4 h19)
    (cut9_6_z_up r 0 9 h22)
    (cut9_8_z_up r 0 6 h23)
    (cut9_4_z_up r 0 8 h20)
    (cut6_0_9_us r 4 h10)
    (cut6_9_z_us r 9 0 h15)
    (cut6_8_9_us r 6 h7)
    (cut6_4_9_8s r h5)
    (cut8_0_z_us r 6 4 h18)
    (cut8_9_z_up r 6 0 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_4_z_us r 6 8 h17)
    (cut4_0_8_us r 4 h13)
    (cut4_9_8_us r 0 h8)
    (cut4_6_8_9s r h6)
    (cut4_8_z_6s r 8 h9)

theorem seed25199 (r : Model) : Yes (asgn r) (seeds 25199) :=
  moveClause r 25199 (sparseMask 0x3301ab01c0061506c106d006f90790079e086908f60961096e0c8d30f330fb30ff3145334533473361336f33ff388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6876 r) rfl
  let h10 := neg h (eq6863 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6569 r) rfl
  let h15 := neg h (eq6565 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h13)
    (cut0_6_5_9s r h10)
    (cut0_8_5_6s r h9)
    (cut0_5_z_8s r 5 h15)
    (cut9_0_z_up r 0 5 h19)
    (cut9_6_z_up r 0 9 h22)
    (cut9_8_z_up r 0 6 h23)
    (cut9_5_z_up r 0 8 h20)
    (cut6_0_9_us r 5 h12)
    (cut6_9_z_us r 9 0 h16)
    (cut6_8_9_us r 6 h7)
    (cut6_5_9_8s r h5)
    (cut8_0_z_us r 6 5 h18)
    (cut8_9_z_up r 6 0 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_5_z_us r 6 8 h17)
    (cut5_0_8_us r 5 h14)
    (cut5_9_8_us r 0 h8)
    (cut5_6_8_9s r h6)
    (cut5_8_z_6s r 8 h11)

theorem seed25200 (r : Model) : Yes (asgn r) (seeds 25200) :=
  moveClause r 25200 (sparseMask 0x4701ab01c006f907800790079e07bb083c084b0856086908ef08f609610968096e0c8d31713179317d33e933ff34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6944 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h9)
    (cut0_6_7_9s r h6)
    (cut0_8_7_6s r h8)
    (cut0_7_z_8s r 7 h11)
    (cut9_0_z_up r 0 7 h16)
    (cut9_6_z_up r 0 9 h19)
    (cut9_8_z_up r 0 6 h22)
    (cut9_7_z_up r 0 8 h21)
    (cut6_0_9_7s r h5)
    (cut6_9_z_us r 9 0 h12)
    (cut6_8_9_us r 6 h7)
    (cut6_7_9_8p r h20)
    (cut8_0_z_us r 6 7 h15)
    (cut8_9_z_up r 6 0 h24)
    (cut8_6_z_9p r 6 h18)
    (cut8_7_z_us r 6 8 h14)
    (cut7_0_8_us r 7 h10)
    (cut7_9_8_up r 0 h23)
    (cut7_6_8_9p r h17)
    (cut7_8_z_us r 8 6 h13)

theorem seed25201 (r : Model) : Yes (asgn r) (seeds 25201) :=
  moveClause r 25201 (sparseMask 0x1c0031106f9079e09130961097509d10c8d30ad30b3313d31453149314d3229340338c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_6_z_9s r 2 h12)
    (cut0_10_z_6s r 2 h10)
    (cut0_2_z_10s r 2 h14)
    (cut9_0_z_up r 0 2 h17)
    (cut9_6_z_up r 0 9 h18)
    (cut9_10_z_up r 0 6)
    (cut9_2_z_10p r 0)
    (cut6_0_9_us r 2 h11)
    (cut6_9_z_us r 9 0 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_2_9_10s r h5)
    (cut10_0_z_up r 6 2)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_2_z_up r 6 10)
    (cut2_0_10_us r 2 h13)
    (cut2_9_10_us r 0 h8)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h9)

theorem seed25202 (r : Model) : Yes (asgn r) (seeds 25202) :=
  moveClause r 25202 (sparseMask 0x1c0041f06f9079e09130961097509e90c8d30af30b5313d31453149324f32ad340338d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h16)
    (cut0_6_z_9s r 3 h12)
    (cut0_10_z_6s r 3 h10)
    (cut0_3_z_10s r 3 h14)
    (cut9_0_z_up r 0 3 h17)
    (cut9_6_z_up r 0 9 h18)
    (cut9_10_z_up r 0 6)
    (cut9_3_z_10p r 0)
    (cut6_0_9_us r 3 h11)
    (cut6_9_z_us r 9 0 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_3_9_10s r h5)
    (cut10_0_z_up r 6 3)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_3_z_up r 6 10)
    (cut3_0_10_us r 3 h13)
    (cut3_9_10_us r 0 h8)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h9)

theorem seed25203 (r : Model) : Yes (asgn r) (seeds 25203) :=
  moveClause r 25203 (sparseMask 0x1c0052706f9079e09130961097509fd0c8d30cb30cd313d3145314932c33301340338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h16)
    (cut0_6_z_9s r 4 h12)
    (cut0_10_z_6s r 4 h10)
    (cut0_4_z_10s r 4 h14)
    (cut9_0_z_up r 0 4 h17)
    (cut9_6_z_up r 0 9 h18)
    (cut9_10_z_up r 0 6)
    (cut9_4_z_10p r 0)
    (cut6_0_9_us r 4 h11)
    (cut6_9_z_us r 9 0 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_4_9_10s r h5)
    (cut10_0_z_up r 6 4)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_4_z_up r 6 10)
    (cut4_0_10_us r 4 h13)
    (cut4_9_10_us r 0 h8)
    (cut4_6_10_9s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed25204 (r : Model) : Yes (asgn r) (seeds 25204) :=
  moveClause r 25204 (sparseMask 0x3301c0062106f9079e096109750c8d30ff3107310f31453347334d3389339b340338e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6896 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6863 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq6571 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h15)
    (cut0_6_5_9s r h11)
    (cut0_10_5_6s r h9)
    (cut0_5_z_10s r 5 h14)
    (cut9_0_z_up r 0 5 h17)
    (cut9_6_z_up r 0 9 h18)
    (cut9_10_z_up r 0 6)
    (cut9_5_z_10p r 0)
    (cut6_0_9_us r 5 h12)
    (cut6_9_z_us r 9 0 h16)
    (cut6_10_9_us r 6 h7)
    (cut6_5_9_10s r h5)
    (cut10_0_z_up r 6 5)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_5_z_up r 6 10)
    (cut5_0_10_us r 5 h13)
    (cut5_9_10_us r 0 h8)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h10)

theorem seed25205 (r : Model) : Yes (asgn r) (seeds 25205) :=
  moveClause r 25205 (sparseMask 0x4701c006f9077c079e07c7083809610966097509cd0c8d317d3185318d3403340534473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 9 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h11)
    (cut0_6_7_9s r h6)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h10)
    (cut9_0_z_up r 0 7 h14)
    (cut9_6_z_up r 0 9 h16)
    (cut9_10_z_up r 0 6)
    (cut9_7_z_10p r 0)
    (cut6_0_9_7s r h5)
    (cut6_9_z_us r 9 0 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_0_z_up r 6 7)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h9)
    (cut7_9_10_up r 0 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed25206 (r : Model) : Yes (asgn r) (seeds 25206) :=
  moveClause r 25206 (sparseMask 0x5101a601c006f9079e087908de0961097509d00c8d31b931bf3403340b347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6961 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq212 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_6_8_9s r h6)
    (cut0_10_8_6s r h7)
    (cut0_8_z_10s r 8 h9)
    (cut9_0_z_up r 0 8 h13)
    (cut9_6_z_up r 0 9 h14)
    (cut9_10_z_up r 0 6)
    (cut9_8_z_10p r 0)
    (cut6_0_9_8s r h5)
    (cut6_9_z_us r 9 0 h11)
    (cut6_10_9_us r 6 h8)
    (cut6_8_9_10p r h15)
    (cut10_0_z_up r 6 8)
    (cut10_9_z_up r 6 0)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut8_0_10_up r 8 h12)
    (cut8_9_10_up r 0)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)

theorem seed25207 (r : Model) : Yes (asgn r) (seeds 25207) :=
  moveClause r 25207 (sparseMask 0x11701c001eb02d4052b05ec07c108560913094b096909fd0a0d0c8d3087308d3159315d317b317f318331e731eb32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 4 0 h18)
    (cut0_7_z_9s r 4 h11)
    (cut0_1_z_7s r 4 h15)
    (cut0_4_z_us r 4 1 h19)
    (cut9_0_z_up r 0 4 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_1_z_up r 0 7 h22)
    (cut9_4_z_up r 0 1 h23)
    (cut7_0_9_us r 4 h9)
    (cut7_9_z_us r 9 0 h16)
    (cut7_1_9_us r 7 h7)
    (cut7_4_9_us r 1 h5)
    (cut1_0_7_us r 4 h14)
    (cut1_9_7_us r 0 h10)
    (cut1_7_z_9s r 7 h8)
    (cut1_4_7_us r 1 h13)
    (cut4_0_z_us r 1 4 h20)
    (cut4_9_z_us r 1 0 h17)
    (cut4_7_z_9s r 1 h6)
    (cut4_1_z_7s r 1 h12)

theorem seed25208 (r : Model) : Yes (asgn r) (seeds 25208) :=
  moveClause r 25208 (sparseMask 0x51018e01ab01c001eb02c302d407c1084a0856087d08ee08f60969096e0a410c8d3175317f31b931e731eb348334c734c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7056 r) rfl
  let h6 := neg h (eq7055 r) rfl
  let h7 := neg h (eq7021 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 1 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_7_8_9s r h7)
    (cut0_1_8_7s r h6)
    (cut0_8_z_us r 8 1 h14)
    (cut9_0_z_up r 0 8 h18)
    (cut9_7_z_up r 0 9 h21)
    (cut9_1_z_up r 0 7 h19)
    (cut9_8_z_up r 0 1 h23)
    (cut7_0_9_8p r h17)
    (cut7_9_z_us r 9 0 h13)
    (cut7_1_9_us r 7 h8)
    (cut7_8_9_up r 1 h22)
    (cut1_0_7_8s r h5)
    (cut1_9_7_us r 0 h11)
    (cut1_7_z_9s r 7 h9)
    (cut1_8_7_us r 1 h12)
    (cut8_0_z_us r 1 8 h16)
    (cut8_9_z_up r 1 0 h24)
    (cut8_7_z_9p r 1 h20)
    (cut8_1_z_us r 1 7 h15)

theorem seed25209 (r : Model) : Yes (asgn r) (seeds 25209) :=
  moveClause r 25209 (sparseMask 0x65018601eb02d407c108560969098509ca0a4d0c8d317f318931e731eb31f3349f34cf34d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7060 r) rfl
  let h6 := neg h (eq7059 r) rfl
  let h7 := neg h (eq7035 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 1 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_7_10_9s r h7)
    (cut0_1_10_7s r h6)
    (cut0_10_z_us r 10 1 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_1_z_up r 0 7 h16)
    (cut9_10_z_up r 0 1)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_1_9_us r 7 h9)
    (cut7_10_9_up r 1 h18)
    (cut1_0_7_10s r h5)
    (cut1_9_7_us r 0 h12)
    (cut1_7_z_9s r 7 h10)
    (cut1_10_7_us r 1 h11)
    (cut10_0_z_up r 1 10)
    (cut10_9_z_up r 1 0)
    (cut10_7_z_up r 1 9)
    (cut10_1_z_up r 1 7)

theorem seed25210 (r : Model) : Yes (asgn r) (seeds 25210) :=
  moveClause r 25210 (sparseMask 0x51018e01ab01c002ff03d103e207c1084a0856087d08ee08f60969096e0aa90c8d3177318131b931e931ed341334153483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6966 r) rfl
  let h7 := neg h (eq6965 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_7_8_9s r h5)
    (cut0_2_8_7s r h7)
    (cut0_8_z_us r 8 2 h14)
    (cut9_0_z_up r 0 8 h18)
    (cut9_7_z_up r 0 9 h21)
    (cut9_2_z_up r 0 7 h19)
    (cut9_8_z_up r 0 2 h23)
    (cut7_0_9_8p r h17)
    (cut7_9_z_us r 9 0 h13)
    (cut7_2_9_us r 7 h8)
    (cut7_8_9_up r 2 h22)
    (cut2_0_7_8s r h6)
    (cut2_9_7_us r 0 h11)
    (cut2_7_z_9s r 7 h9)
    (cut2_8_7_us r 2 h12)
    (cut8_0_z_us r 2 8 h16)
    (cut8_9_z_up r 2 0 h24)
    (cut8_7_z_9p r 2 h20)
    (cut8_2_z_us r 2 7 h15)

theorem seed25211 (r : Model) : Yes (asgn r) (seeds 25211) :=
  moveClause r 25211 (sparseMask 0x250186018702ff03e208560969098509ca0ab30c8d3181318b31e931ed31f3341b341d349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 9 7 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_7_10_9s r h5)
    (cut0_2_10_7s r h7)
    (cut0_10_z_us r 10 2 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_2_z_up r 0 7 h16)
    (cut9_10_z_up r 0 2)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut2_0_7_10s r h6)
    (cut2_9_7_us r 0 h12)
    (cut2_7_z_9s r 7 h10)
    (cut2_10_7_us r 2 h11)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_7_z_up r 2 9)
    (cut10_2_z_up r 2 7)

theorem seed25212 (r : Model) : Yes (asgn r) (seeds 25212) :=
  moveClause r 25212 (sparseMask 0xa301c0031503e2040d04ea07c108560913092f096909d10ad10c8d308b309131533157317b318331e931ed3263328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_7_z_9s r 2 h11)
    (cut0_3_z_7s r 2 h15)
    (cut0_2_z_us r 2 3 h19)
    (cut9_0_z_up r 0 2 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_3_z_up r 0 7 h23)
    (cut9_2_z_up r 0 3 h22)
    (cut7_0_9_us r 2 h10)
    (cut7_9_z_us r 9 0 h16)
    (cut7_3_9_us r 7 h5)
    (cut7_2_9_us r 3 h8)
    (cut3_0_7_us r 2 h14)
    (cut3_9_7_us r 0 h7)
    (cut3_7_z_9s r 7 h6)
    (cut3_2_7_us r 3 h12)
    (cut2_0_z_us r 3 2 h20)
    (cut2_9_z_us r 3 0 h17)
    (cut2_7_z_9s r 3 h9)
    (cut2_3_z_7s r 3 h13)

theorem seed25213 (r : Model) : Yes (asgn r) (seeds 25213) :=
  moveClause r 25213 (sparseMask 0x2501860187040d04ea08560969098509ca0b150c8d31f332633265328f329134273429349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6976 r) rfl
  let h7 := neg h (eq6975 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 9 7 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut0_3_10_7s r h7)
    (cut0_10_z_us r 10 3 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_3_z_up r 0 7 h16)
    (cut9_10_z_up r 0 3)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_3_9_us r 7 h8)
    (cut7_10_9_up r 3 h18)
    (cut3_0_7_10s r h6)
    (cut3_9_7_us r 0 h11)
    (cut3_7_z_9s r 7 h9)
    (cut3_10_7_us r 3 h10)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)

theorem seed25214 (r : Model) : Yes (asgn r) (seeds 25214) :=
  moveClause r 25214 (sparseMask 0x6901c0020102d4051505ec07c108560913092109690a4f0b250c8d30bf30c13159315d317b318331e731eb32cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h18)
    (cut0_7_z_9s r 1 h11)
    (cut0_4_z_7s r 1 h15)
    (cut0_1_z_us r 1 4 h19)
    (cut9_0_z_up r 0 1 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_4_z_up r 0 7 h23)
    (cut9_1_z_up r 0 4 h22)
    (cut7_0_9_us r 1 h10)
    (cut7_9_z_us r 9 0 h16)
    (cut7_4_9_us r 7 h5)
    (cut7_1_9_us r 4 h8)
    (cut4_0_7_us r 1 h14)
    (cut4_9_7_us r 0 h7)
    (cut4_7_z_9s r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut1_0_z_us r 4 1 h20)
    (cut1_9_z_us r 4 0 h17)
    (cut1_7_z_9s r 4 h9)
    (cut1_4_z_7s r 4 h13)

theorem seed25215 (r : Model) : Yes (asgn r) (seeds 25215) :=
  moveClause r 25215 (sparseMask 0xa301c0031503e2051505ec07c108560913092f096909d10b330c8d30bf30c1315b315f317b318331e931ed32cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq396 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h18)
    (cut0_7_z_9s r 2 h11)
    (cut0_4_z_7s r 2 h15)
    (cut0_2_z_us r 2 4 h19)
    (cut9_0_z_up r 0 2 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_4_z_up r 0 7 h23)
    (cut9_2_z_up r 0 4 h22)
    (cut7_0_9_us r 2 h10)
    (cut7_9_z_us r 9 0 h16)
    (cut7_4_9_us r 7 h5)
    (cut7_2_9_us r 4 h8)
    (cut4_0_7_us r 2 h14)
    (cut4_9_7_us r 0 h7)
    (cut4_7_z_9s r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut2_0_z_us r 4 2 h20)
    (cut2_9_z_us r 4 0 h17)
    (cut2_7_z_9s r 4 h9)
    (cut2_4_z_7s r 4 h13)

theorem seed25216 (r : Model) : Yes (asgn r) (seeds 25216) :=
  moveClause r 25216 (sparseMask 0xdd01c0042304ea051505ec07c108560913093d096909e90b410c8d30bf30c1317b318332553257328f329132cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq531 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h18)
    (cut0_7_z_9s r 3 h13)
    (cut0_4_z_7s r 3 h15)
    (cut0_3_z_us r 3 4 h19)
    (cut9_0_z_up r 0 3 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_4_z_up r 0 7 h23)
    (cut9_3_z_up r 0 4 h22)
    (cut7_0_9_us r 3 h12)
    (cut7_9_z_us r 9 0 h16)
    (cut7_4_9_us r 7 h5)
    (cut7_3_9_us r 4 h8)
    (cut4_0_7_us r 3 h14)
    (cut4_9_7_us r 0 h7)
    (cut4_7_z_9s r 7 h6)
    (cut4_3_7_us r 4 h10)
    (cut3_0_z_us r 4 3 h20)
    (cut3_9_z_us r 4 0 h17)
    (cut3_7_z_9s r 4 h9)
    (cut3_4_z_7s r 4 h11)

theorem seed25217 (r : Model) : Yes (asgn r) (seeds 25217) :=
  moveClause r 25217 (sparseMask 0x3d016d01c0051505ec0703079e07c10856096109690b590c8d313f318332c932cb32cf32eb32ed33bd33bf33e133f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6923 r) rfl
  let h9 := neg h (eq6922 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq6801 r) rfl
  let h14 := neg h (eq6800 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6603 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_6_us r 0 h16)
    (cut0_7_6_9s r h7)
    (cut0_4_6_7s r h9)
    (cut0_6_z_us r 6 4 h19)
    (cut9_0_z_up r 0 6 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_4_z_up r 0 7 h22)
    (cut9_6_z_up r 0 4 h23)
    (cut7_0_9_us r 6 h15)
    (cut7_9_z_us r 9 0 h17)
    (cut7_4_9_us r 7 h10)
    (cut7_6_9_us r 4 h5)
    (cut4_0_7_6s r h8)
    (cut4_9_7_us r 0 h12)
    (cut4_7_z_9s r 7 h11)
    (cut4_6_7_us r 4 h14)
    (cut6_0_z_us r 4 6 h20)
    (cut6_9_z_us r 4 0 h18)
    (cut6_7_z_9s r 4 h6)
    (cut6_4_z_7s r 4 h13)

theorem seed25218 (r : Model) : Yes (asgn r) (seeds 25218) :=
  moveClause r 25218 (sparseMask 0x51018e01ab01c0051505db05ec07c1084a0856087d08ee08f60969096e0b6b0c8d31b932cd32cf32eb32ed342b342d3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h12)
    (cut0_7_8_9s r h5)
    (cut0_4_8_7s r h7)
    (cut0_8_z_us r 8 4 h14)
    (cut9_0_z_up r 0 8 h18)
    (cut9_7_z_up r 0 9 h21)
    (cut9_4_z_up r 0 7 h19)
    (cut9_8_z_up r 0 4 h23)
    (cut7_0_9_8p r h17)
    (cut7_9_z_us r 9 0 h13)
    (cut7_4_9_us r 7 h8)
    (cut7_8_9_up r 4 h22)
    (cut4_0_7_8s r h6)
    (cut4_9_7_us r 0 h10)
    (cut4_7_z_9s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_0_z_us r 4 8 h16)
    (cut8_9_z_up r 4 0 h24)
    (cut8_7_z_9p r 4 h20)
    (cut8_4_z_us r 4 7 h15)

theorem seed25219 (r : Model) : Yes (asgn r) (seeds 25219) :=
  moveClause r 25219 (sparseMask 0x650186051505ec07c108560969098509ca0b750c8d31f332cf32d132eb32ed34333435349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut0_4_10_7s r h7)
    (cut0_10_z_us r 10 4 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_4_z_up r 0 7 h16)
    (cut9_10_z_up r 0 4)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_4_9_us r 7 h8)
    (cut7_10_9_up r 4 h18)
    (cut4_0_7_10s r h6)
    (cut4_9_7_us r 0 h11)
    (cut4_7_z_9s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed25220 (r : Model) : Yes (asgn r) (seeds 25220) :=
  moveClause r 25220 (sparseMask 0x1c002f303e2060f06d007c108560913096909d10c8d3071307730e930f1310331633167317b318331ed335b337d337f357d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7146 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h20)
    (cut0_7_z_9s r 2 h11)
    (cut0_5_z_7s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut9_0_z_up r 0 2 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_5_z_up r 0 7 h23)
    (cut9_2_z_up r 0 5 h22)
    (cut7_0_9_us r 2 h10)
    (cut7_9_z_us r 9 0 h19)
    (cut7_5_9_us r 7 h6)
    (cut7_2_9_us r 5 h9)
    (cut5_0_7_us r 2 h15)
    (cut5_9_7_us r 0 h8)
    (cut5_7_z_9s r 7 h7)
    (cut5_2_7_us r 5 h12)
    (cut2_0_5_us r 2 h17)
    (cut2_9_5_us r 0 h14)
    (cut2_7_5_9s r h5)
    (cut2_5_z_7s r 5 h13)

theorem seed25221 (r : Model) : Yes (asgn r) (seeds 25221) :=
  moveClause r 25221 (sparseMask 0x2501860187060f06d008560969097109ca0c8d310931f3335b335f337d337f343f3441349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 0 9 7 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_5_z_up r 0 7 h16)
    (cut9_10_z_up r 0 5)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_5_9_us r 7 h8)
    (cut7_10_9_up r 5 h18)
    (cut5_0_7_10s r h6)
    (cut5_9_7_us r 0 h11)
    (cut5_7_z_9s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_7_z_up r 5 9)
    (cut10_5_z_up r 5 7)

theorem seed25222 (r : Model) : Yes (asgn r) (seeds 25222) :=
  moveClause r 25222 (sparseMask 0x1c001e502d406ed079e07c10856091309690a4f0c8d307b30813129313131413169316d317b318331eb33e333f933fb3633) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7237 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6508 r) rfl
  let h18 := neg h (eq6505 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h20)
    (cut0_7_z_9s r 1 h11)
    (cut0_6_z_7s r 1 h16)
    (cut0_1_z_6s r 1 h18)
    (cut9_0_z_up r 0 1 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut9_6_z_up r 0 7 h23)
    (cut9_1_z_up r 0 6 h22)
    (cut7_0_9_us r 1 h10)
    (cut7_9_z_us r 9 0 h19)
    (cut7_6_9_us r 7 h6)
    (cut7_1_9_us r 6 h9)
    (cut6_0_7_us r 1 h15)
    (cut6_9_7_us r 0 h8)
    (cut6_7_z_9s r 7 h7)
    (cut6_1_7_us r 6 h12)
    (cut1_0_6_us r 1 h17)
    (cut1_9_6_us r 0 h14)
    (cut1_7_6_9s r h5)
    (cut1_6_z_7s r 6 h13)

theorem seed25223 (r : Model) : Yes (asgn r) (seeds 25223) :=
  moveClause r 25223 (sparseMask 0x65018606ed079e07c108560969097509ca0c8d314931f333e333e733f933fb344b344d349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6994 r) rfl
  let h7 := neg h (eq6993 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut0_6_10_7s r h7)
    (cut0_10_z_6s r 10 h13)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut9_6_z_up r 0 7 h16)
    (cut9_10_z_up r 0 6)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_10_9_up r 6 h18)
    (cut6_0_7_10s r h6)
    (cut6_9_7_us r 0 h11)
    (cut6_7_z_9s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)

theorem seed25224 (r : Model) : Yes (asgn r) (seeds 25224) :=
  moveClause r 25224 (sparseMask 0x1ab01c0041304c404d904ea07c1084a0856086d08ee08f609130969096e09e90c8d3097309d3173317b31833261327b3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h14)
    (cut0_7_z_9s r 3 h9)
    (cut0_8_z_7s r 3 h10)
    (cut0_3_z_8s r 3 h12)
    (cut9_0_z_up r 0 3 h17)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_3_z_up r 0 8 h19)
    (cut7_0_9_us r 3 h8)
    (cut7_9_z_us r 9 0 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_3_9_8p r h18)
    (cut8_0_z_us r 7 3 h16)
    (cut8_9_z_up r 7 0 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_3_z_us r 7 8 h15)
    (cut3_0_8_us r 3 h11)
    (cut3_9_8_us r 0 h6)
    (cut3_7_8_9s r h5)
    (cut3_8_z_7s r 8 h7)

theorem seed25225 (r : Model) : Yes (asgn r) (seeds 25225) :=
  moveClause r 25225 (sparseMask 0x1ab01c0051b05c605db05ec07c1084a0856086d08ee08f609130969096e09fd0c8d30c330c53173317b318332cd32df387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_7_z_9s r 4 h9)
    (cut0_8_z_7s r 4 h10)
    (cut0_4_z_8s r 4 h12)
    (cut9_0_z_up r 0 4 h17)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_4_z_up r 0 8 h19)
    (cut7_0_9_us r 4 h8)
    (cut7_9_z_us r 9 0 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_4_9_8p r h18)
    (cut8_0_z_us r 7 4 h16)
    (cut8_9_z_up r 7 0 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_4_z_us r 7 8 h15)
    (cut4_0_8_us r 4 h11)
    (cut4_9_8_us r 0 h6)
    (cut4_7_8_9s r h5)
    (cut4_8_z_7s r 8 h7)

theorem seed25226 (r : Model) : Yes (asgn r) (seeds 25226) :=
  moveClause r 25226 (sparseMask 0x3301ab01c0061506ae06c106d007c1084a0856086d08ee08f60969096e0c8d30f330fb30ff3183335733593367336f3893) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6872 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h11)
    (cut0_7_5_9s r h8)
    (cut0_8_5_7s r h7)
    (cut0_5_z_8s r 5 h13)
    (cut9_0_z_up r 0 5 h17)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_5_z_up r 0 8 h19)
    (cut7_0_9_us r 5 h10)
    (cut7_9_z_us r 9 0 h14)
    (cut7_8_9_up r 7 h22)
    (cut7_5_9_8p r h18)
    (cut8_0_z_us r 7 5 h16)
    (cut8_9_z_up r 7 0 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_5_z_us r 7 8 h15)
    (cut5_0_8_us r 5 h12)
    (cut5_9_8_us r 0 h6)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed25227 (r : Model) : Yes (asgn r) (seeds 25227) :=
  moveClause r 25227 (sparseMask 0x3d01ab01c006f307800791079e07c1083c084a0856086d08ee08f60969096e0c8d3133313b313f318333df33e133e933f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6948 r) rfl
  let h6 := neg h (eq6944 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h10)
    (cut0_7_6_9s r h7)
    (cut0_8_6_7s r h6)
    (cut0_6_z_8s r 6 h12)
    (cut9_0_z_up r 0 6 h16)
    (cut9_7_z_up r 0 9 h21)
    (cut9_8_z_up r 0 7 h23)
    (cut9_6_z_up r 0 8 h18)
    (cut7_0_9_us r 6 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_6_9_8p r h17)
    (cut8_0_z_us r 7 6 h15)
    (cut8_9_z_up r 7 0 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_6_z_us r 7 8 h14)
    (cut6_0_8_us r 6 h11)
    (cut6_9_8_us r 0 h5)
    (cut6_7_8_9p r h19)
    (cut6_8_z_7s r 8 h8)

theorem seed25228 (r : Model) : Yes (asgn r) (seeds 25228) :=
  moveClause r 25228 (sparseMask 0x65018601a607c1084a0856086d08ee08f60969096e097d09d00c8d31c131f33451349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6996 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq196 r) rfl
  let h11 := pos h (eq212 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h7)
    (cut0_7_10_9s r h5)
    (cut0_8_10_7s r h6)
    (cut0_10_z_8s r 10 h8)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h13)
    (cut9_8_z_up r 0 7 h15)
    (cut9_10_z_up r 0 8)
    (cut7_0_9_10p r h10)
    (cut7_9_z_us r 9 0 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_0_z_10p r 7 h11)
    (cut8_9_z_up r 7 0 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed25229 (r : Model) : Yes (asgn r) (seeds 25229) :=
  moveClause r 25229 (sparseMask 0x250186018701a6084a0856086d08ee08f60969096e097d09d00c8d31c131f33451349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6996 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq196 r) rfl
  let h11 := pos h (eq212 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 9 7 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h7)
    (cut0_7_10_9s r h5)
    (cut0_8_10_7s r h6)
    (cut0_10_z_8s r 10 h8)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h13)
    (cut9_8_z_up r 0 7 h15)
    (cut9_10_z_up r 0 8)
    (cut7_0_9_10p r h10)
    (cut7_9_z_us r 9 0 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_0_z_10p r 7 h11)
    (cut8_9_z_up r 7 0 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed25230 (r : Model) : Yes (asgn r) (seeds 25230) :=
  moveClause r 25230 (sparseMask 0x1c001fd02aa07c1085609130969097909ca0a4f0c8d30ab30b1317b318331873189322738b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6640 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_7_z_9s r 1 h10)
    (cut0_10_z_7s r 1 h8)
    (cut0_1_z_10s r 1 h12)
    (cut9_0_z_up r 0 1 h15)
    (cut9_7_z_up r 0 9 h17)
    (cut9_10_z_up r 0 7)
    (cut9_1_z_10p r 0)
    (cut7_0_9_us r 1 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_1_9_10p r h16)
    (cut10_0_z_up r 7 1)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)
    (cut10_1_z_up r 7 10)
    (cut1_0_10_us r 1 h11)
    (cut1_9_10_us r 0 h6)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h7)

theorem seed25231 (r : Model) : Yes (asgn r) (seeds 25231) :=
  moveClause r 25231 (sparseMask 0x1c0031103b807c1085609130969097909ca09d10c8d30ad30b3317b31833187318b322938c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6641 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_7_z_9s r 2 h10)
    (cut0_10_z_7s r 2 h8)
    (cut0_2_z_10s r 2 h12)
    (cut9_0_z_up r 0 2 h15)
    (cut9_7_z_up r 0 9 h17)
    (cut9_10_z_up r 0 7)
    (cut9_2_z_10p r 0)
    (cut7_0_9_us r 2 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_2_9_10p r h16)
    (cut10_0_z_up r 7 2)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)
    (cut10_2_z_up r 7 10)
    (cut2_0_10_us r 2 h11)
    (cut2_9_10_us r 0 h6)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h7)

theorem seed25232 (r : Model) : Yes (asgn r) (seeds 25232) :=
  moveClause r 25232 (sparseMask 0x1c0052705c207c1085609130969097909ca09fd0c8d30cb30cd317b3183318732d1330138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_7_z_9s r 4 h10)
    (cut0_10_z_7s r 4 h8)
    (cut0_4_z_10s r 4 h12)
    (cut9_0_z_up r 0 4 h15)
    (cut9_7_z_up r 0 9 h17)
    (cut9_10_z_up r 0 7)
    (cut9_4_z_10p r 0)
    (cut7_0_9_us r 4 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_4_9_10p r h16)
    (cut10_0_z_up r 7 4)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)
    (cut10_4_z_up r 7 10)
    (cut4_0_10_us r 4 h11)
    (cut4_9_10_us r 0 h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed25233 (r : Model) : Yes (asgn r) (seeds 25233) :=
  moveClause r 25233 (sparseMask 0x3d01c006ff077c07c1083808560969097909ca0c8d313f3147314f318333e133e734053411) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6958 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h12)
    (cut0_7_6_9s r h8)
    (cut0_10_6_7s r h6)
    (cut0_6_z_10s r 6 h11)
    (cut9_0_z_up r 0 6 h14)
    (cut9_7_z_up r 0 9 h17)
    (cut9_10_z_up r 0 7)
    (cut9_6_z_10p r 0)
    (cut7_0_9_us r 6 h9)
    (cut7_9_z_us r 9 0 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_0_z_up r 7 6)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h10)
    (cut6_9_10_us r 0 h5)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h7)

theorem seed25234 (r : Model) : Yes (asgn r) (seeds 25234) :=
  moveClause r 25234 (sparseMask 0x51018e01a601c007c1085608790969097909ca09d00c8d31b931bf34573483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6999 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq200 r) rfl
  let h11 := pos h (eq212 r) rfl
  let h12 := pos h (eq225 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h8)
    (cut0_7_8_9s r h5)
    (cut0_10_8_7s r h6)
    (cut0_8_z_10s r 8 h7)
    (cut9_0_z_up r 0 8 h12)
    (cut9_7_z_up r 0 9 h13)
    (cut9_10_z_up r 0 7)
    (cut9_8_z_10p r 0)
    (cut7_0_9_8p r h10)
    (cut7_9_z_us r 9 0 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_0_z_up r 7 8)
    (cut10_9_z_up r 7 0)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h11)
    (cut8_9_10_up r 0)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed25235 (r : Model) : Yes (asgn r) (seeds 25235) :=
  moveClause r 25235 (sparseMask 0xdd01aa01c001f102c202d4042304d804ea087308f60913093d096e09e909f90c8d30933099318f319331b731bb31ef3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 3 0 h14)
    (cut0_8_z_9s r 3 h8)
    (cut0_1_z_8s r 3 h12)
    (cut0_3_z_us r 3 1 h15)
    (cut9_0_z_up r 0 3 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut9_3_z_up r 0 1 h22)
    (cut8_0_9_up r 3 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_1_9_up r 8 h19)
    (cut8_3_9_up r 1 h21)
    (cut1_0_8_us r 3 h11)
    (cut1_9_8_us r 0 h7)
    (cut1_8_z_9s r 8 h6)
    (cut1_3_8_us r 1 h10)
    (cut3_0_z_us r 1 3 h16)
    (cut3_9_z_us r 1 0 h13)
    (cut3_8_z_9s r 1 h5)
    (cut3_1_z_8s r 1 h9)

theorem seed25236 (r : Model) : Yes (asgn r) (seeds 25236) :=
  moveClause r 25236 (sparseMask 0x11701aa01c001f102c202d4052b05da05ec087308f60913094b096e09fd0a0d0c8d309330993197319b31b731bb31ef32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6665 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6517 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_8_z_9s r 4 h8)
    (cut0_1_z_8s r 4 h12)
    (cut0_4_z_us r 4 1 h15)
    (cut9_0_z_up r 0 4 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut9_4_z_up r 0 1 h22)
    (cut8_0_9_up r 4 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_1_9_up r 8 h19)
    (cut8_4_9_up r 1 h21)
    (cut1_0_8_us r 4 h11)
    (cut1_9_8_us r 0 h7)
    (cut1_8_z_9s r 8 h6)
    (cut1_4_8_us r 1 h10)
    (cut4_0_z_us r 1 4 h16)
    (cut4_9_z_us r 1 0 h13)
    (cut4_8_z_9s r 1 h5)
    (cut4_1_z_8s r 1 h9)

theorem seed25237 (r : Model) : Yes (asgn r) (seeds 25237) :=
  moveClause r 25237 (sparseMask 0x33014501aa01c001f102c202d4062506c006d0087308f60957096e0a1d0c8d30ff319f31a331bb31ef336d338334ab34ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7042 r) rfl
  let h6 := neg h (eq7041 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 1 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_5_us r 0 h13)
    (cut0_8_5_9s r h8)
    (cut0_1_5_8s r h6)
    (cut0_5_z_us r 5 1 h15)
    (cut9_0_z_up r 0 5 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_1_z_up r 0 8 h20)
    (cut9_5_z_up r 0 1 h22)
    (cut8_0_9_up r 5 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_1_9_up r 8 h19)
    (cut8_5_9_up r 1 h21)
    (cut1_0_8_5s r h5)
    (cut1_9_8_us r 0 h10)
    (cut1_8_z_9s r 8 h9)
    (cut1_5_8_us r 1 h12)
    (cut5_0_z_us r 1 5 h16)
    (cut5_9_z_us r 1 0 h14)
    (cut5_8_z_9s r 1 h7)
    (cut5_1_z_8s r 1 h11)

theorem seed25238 (r : Model) : Yes (asgn r) (seeds 25238) :=
  moveClause r 25238 (sparseMask 0x3d016d01aa01c0030503d003e207030790079e087308f60961096e0a970c8d313f31a931ad31bd31f133a133a333ef33ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6947 r) rfl
  let h7 := neg h (eq6909 r) rfl
  let h8 := neg h (eq6908 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_6_us r 0 h13)
    (cut0_8_6_9s r h6)
    (cut0_2_6_8s r h8)
    (cut0_6_z_us r 6 2 h15)
    (cut9_0_z_up r 0 6 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_2_z_up r 0 8 h20)
    (cut9_6_z_up r 0 2 h22)
    (cut8_0_9_up r 6 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_2_9_up r 8 h19)
    (cut8_6_9_up r 2 h21)
    (cut2_0_8_6s r h7)
    (cut2_9_8_us r 0 h10)
    (cut2_8_z_9s r 8 h9)
    (cut2_6_8_us r 2 h12)
    (cut6_0_z_us r 2 6 h16)
    (cut6_9_z_us r 2 0 h14)
    (cut6_8_z_9s r 2 h5)
    (cut6_2_z_8s r 2 h11)

theorem seed25239 (r : Model) : Yes (asgn r) (seeds 25239) :=
  moveClause r 25239 (sparseMask 0x2501a3030503d003e208f6096e09850ab30c8d31bd31c531f131f3345f346134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 9 8 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_8_10_9s r h5)
    (cut0_2_10_8s r h7)
    (cut0_10_z_us r 10 2 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_2_z_up r 0 8 h14)
    (cut9_10_z_up r 0 2)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut2_0_8_10s r h6)
    (cut2_9_8_us r 0 h11)
    (cut2_8_z_9s r 8 h9)
    (cut2_10_8_us r 2 h10)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_8_z_up r 2 9)
    (cut10_2_z_up r 2 8)

theorem seed25240 (r : Model) : Yes (asgn r) (seeds 25240) :=
  moveClause r 25240 (sparseMask 0x2501a3041304d804ea08f6096e09850b150c8d31f3327b327d32933467346934a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7008 r) rfl
  let h7 := neg h (eq7007 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 9 8 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_3_10_8s r h7)
    (cut0_10_z_us r 10 3 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_3_z_up r 0 8 h14)
    (cut9_10_z_up r 0 3)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_3_9_up r 8 h13)
    (cut8_10_9_up r 3)
    (cut3_0_8_10s r h6)
    (cut3_9_8_us r 0 h10)
    (cut3_8_z_9s r 8 h8)
    (cut3_10_8_us r 3 h9)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_8_z_up r 3 9)
    (cut10_3_z_up r 3 8)

theorem seed25241 (r : Model) : Yes (asgn r) (seeds 25241) :=
  moveClause r 25241 (sparseMask 0x6901aa01c0020102c202d4051b05da05ec087308f609130921096e0a4f0b250c8d30c330c53197319b31b731ef32df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq258 r) rfl
  let h16 := neg h (eq54 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_8_z_9s r 1 h8)
    (cut0_4_z_8s r 1 h12)
    (cut0_1_z_us r 1 4 h15)
    (cut9_0_z_up r 0 1 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_4_z_up r 0 8 h22)
    (cut9_1_z_up r 0 4 h20)
    (cut8_0_9_up r 1 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_4_9_up r 8 h21)
    (cut8_1_9_up r 4 h19)
    (cut4_0_8_us r 1 h11)
    (cut4_9_8_us r 0 h6)
    (cut4_8_z_9s r 8 h5)
    (cut4_1_8_us r 4 h9)
    (cut1_0_z_us r 4 1 h16)
    (cut1_9_z_us r 4 0 h13)
    (cut1_8_z_9s r 4 h7)
    (cut1_4_z_8s r 4 h10)

theorem seed25242 (r : Model) : Yes (asgn r) (seeds 25242) :=
  moveClause r 25242 (sparseMask 0xa301aa01c0031503d003e2051b05da05ec087308f60913092f096e09d10b330c8d30c330c53199319d31b731f132df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_8_z_9s r 2 h8)
    (cut0_4_z_8s r 2 h12)
    (cut0_2_z_us r 2 4 h15)
    (cut9_0_z_up r 0 2 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_4_z_up r 0 8 h22)
    (cut9_2_z_up r 0 4 h20)
    (cut8_0_9_up r 2 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_4_9_up r 8 h21)
    (cut8_2_9_up r 4 h19)
    (cut4_0_8_us r 2 h11)
    (cut4_9_8_us r 0 h6)
    (cut4_8_z_9s r 8 h5)
    (cut4_2_8_us r 4 h9)
    (cut2_0_z_us r 4 2 h16)
    (cut2_9_z_us r 4 0 h13)
    (cut2_8_z_9s r 4 h7)
    (cut2_4_z_8s r 4 h10)

theorem seed25243 (r : Model) : Yes (asgn r) (seeds 25243) :=
  moveClause r 25243 (sparseMask 0x47018f01aa01c0051b05da05ec07cb084a0856087308ee08f60969096e0b630c8d317d32db32dd32df32ef342b342d344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6978 r) rfl
  let h7 := neg h (eq6977 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq999 r) rfl
  let h15 := neg h (eq201 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_7_us r 0 h12)
    (cut0_8_7_9s r h5)
    (cut0_4_7_8s r h7)
    (cut0_7_z_us r 7 4 h14)
    (cut9_0_z_up r 0 7 h17)
    (cut9_8_z_up r 0 9 h23)
    (cut9_4_z_up r 0 8 h19)
    (cut9_7_z_up r 0 4 h21)
    (cut8_0_9_up r 7 h16)
    (cut8_9_z_up r 9 0 h24)
    (cut8_4_9_up r 8 h18)
    (cut8_7_9_up r 4 h20)
    (cut4_0_8_7s r h6)
    (cut4_9_8_us r 0 h9)
    (cut4_8_z_9s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_0_z_us r 4 7 h15)
    (cut7_9_z_us r 4 0 h13)
    (cut7_8_z_9p r 4 h22)
    (cut7_4_z_8s r 4 h10)

theorem seed25244 (r : Model) : Yes (asgn r) (seeds 25244) :=
  moveClause r 25244 (sparseMask 0x65051b05da05ec087308f6096e09850b750c8d31f332df32e132ef346f347134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_4_10_8s r h7)
    (cut0_10_z_us r 10 4 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_4_z_up r 0 8 h14)
    (cut9_10_z_up r 0 4)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_0_8_10s r h6)
    (cut4_9_8_us r 0 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed25245 (r : Model) : Yes (asgn r) (seeds 25245) :=
  moveClause r 25245 (sparseMask 0x2501a3051b05da05ec08f6096e09850b750c8d31f332df32e132ef346f347134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 9 8 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_4_10_8s r h7)
    (cut0_10_z_us r 10 4 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_4_z_up r 0 8 h14)
    (cut9_10_z_up r 0 4)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_0_8_10s r h6)
    (cut4_9_8_us r 0 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed25246 (r : Model) : Yes (asgn r) (seeds 25246) :=
  moveClause r 25246 (sparseMask 0x1aa01c001df02c202d4061506c006d0087308f60913096e0a4f0c8d306f307530f330fb3101319f31a331b7336f3383352b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7105 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6502 r) rfl
  let h15 := neg h (eq6499 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h16)
    (cut0_8_z_9s r 1 h8)
    (cut0_5_z_8s r 1 h13)
    (cut0_1_z_5s r 1 h15)
    (cut9_0_z_up r 0 1 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_5_z_up r 0 8 h22)
    (cut9_1_z_up r 0 5 h20)
    (cut8_0_9_up r 1 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_5_9_up r 8 h21)
    (cut8_1_9_up r 5 h19)
    (cut5_0_8_us r 1 h12)
    (cut5_9_8_us r 0 h7)
    (cut5_8_z_9s r 8 h6)
    (cut5_1_8_us r 5 h9)
    (cut1_0_5_us r 1 h14)
    (cut1_9_5_us r 0 h11)
    (cut1_8_5_9s r h5)
    (cut1_5_z_8s r 5 h10)

theorem seed25247 (r : Model) : Yes (asgn r) (seeds 25247) :=
  moveClause r 25247 (sparseMask 0x2501a3061506c006d008f6096e09710c8d310931f3336f337333833477347934a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7016 r) rfl
  let h7 := neg h (eq7015 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 9 8 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_5_10_8s r h7)
    (cut0_10_z_5s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_5_z_up r 0 8 h14)
    (cut9_10_z_up r 0 5)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_5_9_up r 8 h13)
    (cut8_10_9_up r 5)
    (cut5_0_8_10s r h6)
    (cut5_9_8_us r 0 h10)
    (cut5_8_z_9s r 8 h8)
    (cut5_10_8_us r 5 h9)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed25248 (r : Model) : Yes (asgn r) (seeds 25248) :=
  moveClause r 25248 (sparseMask 0x3301aa01c0060906c006d006f30790079e087308f6096e0c8d30df30e730ff313b3343334933633365336d33f133ff3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6861 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h14)
    (cut0_8_5_9s r h8)
    (cut0_6_5_8s r h12)
    (cut0_5_z_6s r 5 h16)
    (cut9_0_z_up r 0 5 h18)
    (cut9_8_z_up r 0 9 h23)
    (cut9_6_z_up r 0 8 h22)
    (cut9_5_z_up r 0 6 h20)
    (cut8_0_9_up r 5 h17)
    (cut8_9_z_up r 9 0 h24)
    (cut8_6_9_up r 8 h21)
    (cut8_5_9_up r 6 h19)
    (cut6_0_8_us r 5 h13)
    (cut6_9_8_us r 0 h7)
    (cut6_8_z_9s r 8 h6)
    (cut6_5_8_us r 6 h9)
    (cut5_0_6_us r 5 h15)
    (cut5_9_6_us r 0 h11)
    (cut5_8_6_9s r h5)
    (cut5_6_z_8s r 6 h10)

theorem seed25249 (r : Model) : Yes (asgn r) (seeds 25249) :=
  moveClause r 25249 (sparseMask 0x6506f30790079e087308f6096e09750c8d314931f333f133f533ff347f348134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7020 r) rfl
  let h7 := neg h (eq7019 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_6_10_8s r h7)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_6_z_up r 0 8 h14)
    (cut9_10_z_up r 0 6)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut6_0_8_10s r h6)
    (cut6_9_8_us r 0 h10)
    (cut6_8_z_9s r 8 h8)
    (cut6_10_8_us r 6 h9)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed25250 (r : Model) : Yes (asgn r) (seeds 25250) :=
  moveClause r 25250 (sparseMask 0x2501a306f30790079e08f6096e09750c8d314931f333f133f533ff347f348134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7020 r) rfl
  let h7 := neg h (eq7019 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 9 8 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut0_6_10_8s r h7)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut9_6_z_up r 0 8 h14)
    (cut9_10_z_up r 0 6)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut6_0_8_10s r h6)
    (cut6_9_8_us r 0 h10)
    (cut6_8_z_9s r 8 h8)
    (cut6_10_8_us r 6 h9)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed25251 (r : Model) : Yes (asgn r) (seeds 25251) :=
  moveClause r 25251 (sparseMask 0x65018a07bb084a0856087308ee08f60968096e097909cc0c8d318731f3348534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := pos h (eq198 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 0 9 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h7)
    (cut0_8_10_9s r h5)
    (cut0_7_10_8s r h6)
    (cut0_10_z_7s r 10 h8)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h13)
    (cut9_7_z_up r 0 8 h11)
    (cut9_10_z_up r 0 7)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h15)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut7_0_8_10p r h9)
    (cut7_9_8_up r 0 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed25252 (r : Model) : Yes (asgn r) (seeds 25252) :=
  moveClause r 25252 (sparseMask 0x25018a01a307bb084a085608ee08f60968096e097909cc0c8d318731f3348534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := pos h (eq198 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 0 9 8 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h7)
    (cut0_8_10_9s r h5)
    (cut0_7_10_8s r h6)
    (cut0_10_z_7s r 10 h8)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h13)
    (cut9_7_z_up r 0 8 h11)
    (cut9_10_z_up r 0 7)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h15)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut7_0_8_10p r h9)
    (cut7_9_8_up r 0 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed25253 (r : Model) : Yes (asgn r) (seeds 25253) :=
  moveClause r 25253 (sparseMask 0x1aa01c001fd087308f60913096e097d0a4f0c8d30ab30b131b731c131c3322738b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6669 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h12)
    (cut0_8_z_9s r 1 h9)
    (cut0_10_z_8s r 1 h8)
    (cut0_1_z_10s r 1 h11)
    (cut9_0_z_up r 0 1 h14)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_1_z_10p r 0)
    (cut8_0_9_up r 1 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut8_1_9_10p r )
    (cut10_0_z_up r 8 1)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_1_z_up r 8 10)
    (cut1_0_10_us r 1 h10)
    (cut1_9_10_us r 0 h6)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h7)

theorem seed25254 (r : Model) : Yes (asgn r) (seeds 25254) :=
  moveClause r 25254 (sparseMask 0x1aa01c00311087308f60913096e097d09d10c8d30ad30b331b731c131c5322938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h12)
    (cut0_8_z_9s r 2 h9)
    (cut0_10_z_8s r 2 h8)
    (cut0_2_z_10s r 2 h11)
    (cut9_0_z_up r 0 2 h14)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_2_z_10p r 0)
    (cut8_0_9_up r 2 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut8_2_9_10p r )
    (cut10_0_z_up r 8 2)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_2_z_up r 8 10)
    (cut2_0_10_us r 2 h10)
    (cut2_9_10_us r 0 h6)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h7)

theorem seed25255 (r : Model) : Yes (asgn r) (seeds 25255) :=
  moveClause r 25255 (sparseMask 0x1aa01c0041f087308f60913096e097d09e90c8d30af30b531b731c1327d32ad38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h12)
    (cut0_8_z_9s r 3 h9)
    (cut0_10_z_8s r 3 h8)
    (cut0_3_z_10s r 3 h11)
    (cut9_0_z_up r 0 3 h14)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_3_z_10p r 0)
    (cut8_0_9_up r 3 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut8_3_9_10p r )
    (cut10_0_z_up r 8 3)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_3_z_up r 8 10)
    (cut3_0_10_us r 3 h10)
    (cut3_9_10_us r 0 h6)
    (cut3_8_10_9s r h5)
    (cut3_10_z_8s r 10 h7)

theorem seed25256 (r : Model) : Yes (asgn r) (seeds 25256) :=
  moveClause r 25256 (sparseMask 0x1aa01c00527087308f60913096e097d09fd0c8d30cb30cd31b731c132e1330138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h12)
    (cut0_8_z_9s r 4 h9)
    (cut0_10_z_8s r 4 h8)
    (cut0_4_z_10s r 4 h11)
    (cut9_0_z_up r 0 4 h14)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_4_z_10p r 0)
    (cut8_0_9_up r 4 h13)
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut8_4_9_10p r )
    (cut10_0_z_up r 8 4)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_4_z_up r 8 10)
    (cut4_0_10_us r 4 h10)
    (cut4_9_10_us r 0 h6)
    (cut4_8_10_9s r h5)
    (cut4_10_z_8s r 10 h7)

theorem seed25257 (r : Model) : Yes (asgn r) (seeds 25257) :=
  moveClause r 25257 (sparseMask 0x3d01aa01c006ff087308de08f6096e097d0c8d313f3147314f33ef33f5340b3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6947 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6607 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := pos h (eq214 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h11)
    (cut0_8_6_9s r h8)
    (cut0_10_6_8s r h6)
    (cut0_6_z_10s r 6 h10)
    (cut9_0_z_up r 0 6 h13)
    (cut9_8_z_up r 0 9 h15)
    (cut9_10_z_up r 0 8)
    (cut9_6_z_10p r 0)
    (cut8_0_9_up r 6 h12)
    (cut8_9_z_up r 9 0 h16)
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut10_0_z_up r 8 6)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut6_0_10_us r 6 h9)
    (cut6_9_10_us r 0 h5)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h7)

theorem seed25258 (r : Model) : Yes (asgn r) (seeds 25258) :=
  moveClause r 25258 (sparseMask 0x4701aa01c007c7087308f60966096e097d09cc0c8d317d3185318d344f3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6995 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6638 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := pos h (eq214 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 0 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h9)
    (cut0_8_7_9s r h6)
    (cut0_10_7_8s r h5)
    (cut0_7_z_10s r 7 h8)
    (cut9_0_z_up r 0 7 h11)
    (cut9_8_z_up r 0 9 h12)
    (cut9_10_z_up r 0 8)
    (cut9_7_z_10p r 0)
    (cut8_0_9_up r 7 h10)
    (cut8_9_z_up r 9 0 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_0_z_up r 8 7)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_0_10_us r 7 h7)
    (cut7_9_10_up r 0 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed25259 (r : Model) : Yes (asgn r) (seeds 25259) :=
  moveClause r 25259 (sparseMask 0x11701c001fd052b05ec0913094b098109fd0a0d0c8d30ab30b131f531f732033207322732f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6719 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 10 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_10_z_9s r 4 h10)
    (cut0_1_z_10s r 4 h12)
    (cut0_4_z_us r 4 1 h15)
    (cut9_0_z_up r 0 4 h17)
    (cut9_10_z_up r 0 9)
    (cut9_1_z_10p r 0)
    (cut9_4_z_up r 0 1 h18)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut1_0_10_us r 4 h11)
    (cut1_9_10_us r 0 h6)
    (cut1_10_z_9s r 10 h9)
    (cut1_4_10_us r 1 h8)
    (cut4_0_z_us r 1 4 h16)
    (cut4_9_z_us r 1 0 h13)
    (cut4_10_z_9s r 1 h5)
    (cut4_1_z_10s r 1 h7)

theorem seed25260 (r : Model) : Yes (asgn r) (seeds 25260) :=
  moveClause r 25260 (sparseMask 0xdd01c00311042304ea0913093d098109e90a6d0c8d30ad30b331f531f931fd320132293295) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6774 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq531 r) rfl
  let h16 := neg h (eq112 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 9 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 3 0 h14)
    (cut0_10_z_9s r 3 h10)
    (cut0_2_z_10s r 3 h12)
    (cut0_3_z_us r 3 2 h15)
    (cut9_0_z_up r 0 3 h17)
    (cut9_10_z_up r 0 9)
    (cut9_2_z_10p r 0)
    (cut9_3_z_up r 0 2 h18)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)
    (cut10_2_z_up r 9 10)
    (cut10_3_z_up r 9 2)
    (cut2_0_10_us r 3 h11)
    (cut2_9_10_us r 0 h6)
    (cut2_10_z_9s r 10 h9)
    (cut2_3_10_us r 2 h8)
    (cut3_0_z_us r 2 3 h16)
    (cut3_9_z_us r 2 0 h13)
    (cut3_10_z_9s r 2 h5)
    (cut3_2_z_10s r 2 h7)

theorem seed25261 (r : Model) : Yes (asgn r) (seeds 25261) :=
  moveClause r 25261 (sparseMask 0x11701c00311052b05ec0913094b098109fd0a7d0c8d30ad30b331f531f932053209322932f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 10 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_10_z_9s r 4 h10)
    (cut0_2_z_10s r 4 h12)
    (cut0_4_z_us r 4 2 h15)
    (cut9_0_z_up r 0 4 h17)
    (cut9_10_z_up r 0 9)
    (cut9_2_z_10p r 0)
    (cut9_4_z_up r 0 2 h18)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_2_z_up r 9 10)
    (cut10_4_z_up r 9 2)
    (cut2_0_10_us r 4 h11)
    (cut2_9_10_us r 0 h6)
    (cut2_10_z_9s r 10 h9)
    (cut2_4_10_us r 2 h8)
    (cut4_0_z_us r 2 4 h16)
    (cut4_9_z_us r 2 0 h13)
    (cut4_10_z_9s r 2 h5)
    (cut4_2_z_10s r 2 h7)

theorem seed25262 (r : Model) : Yes (asgn r) (seeds 25262) :=
  moveClause r 25262 (sparseMask 0x3d016d01c003110703079e096109810a970c8d313f31f932153219322933a933ab3403340f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6963 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6913 r) rfl
  let h8 := neg h (eq6912 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_6_us r 0 h13)
    (cut0_10_6_9s r h5)
    (cut0_2_6_10s r h8)
    (cut0_6_z_us r 6 2 h15)
    (cut9_0_z_up r 0 6 h17)
    (cut9_10_z_up r 0 9)
    (cut9_2_z_10p r 0)
    (cut9_6_z_up r 0 2 h18)
    (cut10_0_z_up r 9 6)
    (cut10_9_z_up r 9 0)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut2_0_10_6s r h7)
    (cut2_9_10_us r 0 h9)
    (cut2_10_z_9s r 10 h12)
    (cut2_6_10_us r 2 h11)
    (cut6_0_z_us r 2 6 h16)
    (cut6_9_z_us r 2 0 h14)
    (cut6_10_z_9s r 2 h6)
    (cut6_2_z_10s r 2 h10)

theorem seed25263 (r : Model) : Yes (asgn r) (seeds 25263) :=
  moveClause r 25263 (sparseMask 0xa301c0031503e2041f0913092f098109d10ad10c8d30af30b531f531f931fd3201329532ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq396 r) rfl
  let h16 := neg h (eq83 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 9 10 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_10_z_9s r 2 h10)
    (cut0_3_z_10s r 2 h12)
    (cut0_2_z_us r 2 3 h15)
    (cut9_0_z_up r 0 2 h17)
    (cut9_10_z_up r 0 9)
    (cut9_3_z_10p r 0)
    (cut9_2_z_up r 0 3 h18)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)
    (cut10_3_z_up r 9 10)
    (cut10_2_z_up r 9 3)
    (cut3_0_10_us r 2 h11)
    (cut3_9_10_us r 0 h5)
    (cut3_10_z_9s r 10 h6)
    (cut3_2_10_us r 3 h7)
    (cut2_0_z_us r 3 2 h16)
    (cut2_9_z_us r 3 0 h13)
    (cut2_10_z_9s r 3 h9)
    (cut2_3_z_10s r 3 h8)

theorem seed25264 (r : Model) : Yes (asgn r) (seeds 25264) :=
  moveClause r 25264 (sparseMask 0x11701c0041f052b05ec0913094b098109fd0adf0c8d30af30b531f53295329b329d32ad32f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq663 r) rfl
  let h16 := neg h (eq141 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_10_z_9s r 4 h10)
    (cut0_3_z_10s r 4 h12)
    (cut0_4_z_us r 4 3 h15)
    (cut9_0_z_up r 0 4 h17)
    (cut9_10_z_up r 0 9)
    (cut9_3_z_10p r 0)
    (cut9_4_z_up r 0 3 h18)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_3_z_up r 9 10)
    (cut10_4_z_up r 9 3)
    (cut3_0_10_us r 4 h11)
    (cut3_9_10_us r 0 h6)
    (cut3_10_z_9s r 10 h9)
    (cut3_4_10_us r 3 h8)
    (cut4_0_z_us r 3 4 h16)
    (cut4_9_z_us r 3 0 h13)
    (cut4_10_z_9s r 3 h5)
    (cut4_3_z_10s r 3 h7)

theorem seed25265 (r : Model) : Yes (asgn r) (seeds 25265) :=
  moveClause r 25265 (sparseMask 0x5101ab01c0041f04d6087d08f6096e09810b0b0c8d31b9329532ab32ad346734693489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq7008 r) rfl
  let h7 := neg h (eq7007 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_10_8_9s r h5)
    (cut0_3_8_10s r h7)
    (cut0_8_z_us r 8 3 h12)
    (cut9_0_z_up r 0 8 h14)
    (cut9_10_z_up r 0 9)
    (cut9_3_z_10p r 0)
    (cut9_8_z_up r 0 3 h16)
    (cut10_0_z_up r 9 8)
    (cut10_9_z_up r 9 0)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut3_0_10_8s r h6)
    (cut3_9_10_us r 0 h8)
    (cut3_10_z_9s r 10 h10)
    (cut3_8_10_us r 3 h9)
    (cut8_0_z_us r 3 8 h13)
    (cut8_9_z_up r 3 0 h17)
    (cut8_10_z_9p r 3)
    (cut8_3_z_10p r 3 h15)

theorem seed25266 (r : Model) : Yes (asgn r) (seeds 25266) :=
  moveClause r 25266 (sparseMask 0x5101ab01c0052705d8087d08f6096e09810b6b0c8d31b932f132ff3301346f34713489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_10_8_9s r h5)
    (cut0_4_8_10s r h7)
    (cut0_8_z_us r 8 4 h12)
    (cut9_0_z_up r 0 8 h14)
    (cut9_10_z_up r 0 9)
    (cut9_4_z_10p r 0)
    (cut9_8_z_up r 0 4 h16)
    (cut10_0_z_up r 9 8)
    (cut10_9_z_up r 9 0)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut4_0_10_8s r h6)
    (cut4_9_10_us r 0 h8)
    (cut4_10_z_9s r 10 h10)
    (cut4_8_10_us r 4 h9)
    (cut8_0_z_us r 4 8 h13)
    (cut8_9_z_up r 4 0 h17)
    (cut8_10_z_9p r 4)
    (cut8_4_z_10p r 4 h15)

theorem seed25267 (r : Model) : Yes (asgn r) (seeds 25267) :=
  moveClause r 25267 (sparseMask 0x1c002f303e206210913098109d10c8d3071307731033107310f31f5320d32113387339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 9 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_10_z_9s r 2 h10)
    (cut0_5_z_10s r 2 h12)
    (cut0_2_z_5s r 2 h15)
    (cut9_0_z_up r 0 2 h17)
    (cut9_10_z_up r 0 9)
    (cut9_5_z_10p r 0)
    (cut9_2_z_up r 0 5 h18)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)
    (cut10_5_z_up r 9 10)
    (cut10_2_z_up r 9 5)
    (cut5_0_10_us r 2 h11)
    (cut5_9_10_us r 0 h6)
    (cut5_10_z_9s r 10 h7)
    (cut5_2_10_us r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_9_5_us r 0 h13)
    (cut2_10_5_9s r h5)
    (cut2_5_z_10s r 5 h9)

theorem seed25268 (r : Model) : Yes (asgn r) (seeds 25268) :=
  moveClause r 25268 (sparseMask 0x1c0040104ea06210913098109e90c8d307330793107310f31f53239329f32a13387339b35c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 0 9 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h16)
    (cut0_10_z_9s r 3 h11)
    (cut0_5_z_10s r 3 h13)
    (cut0_3_z_5s r 3 h15)
    (cut9_0_z_up r 0 3 h17)
    (cut9_10_z_up r 0 9)
    (cut9_5_z_10p r 0)
    (cut9_3_z_up r 0 5 h18)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)
    (cut10_5_z_up r 9 10)
    (cut10_3_z_up r 9 5)
    (cut5_0_10_us r 3 h12)
    (cut5_9_10_us r 0 h6)
    (cut5_10_z_9s r 10 h7)
    (cut5_3_10_us r 5 h8)
    (cut3_0_5_us r 3 h14)
    (cut3_9_5_us r 0 h10)
    (cut3_10_5_9s r h5)
    (cut3_5_z_10s r 5 h9)

theorem seed25269 (r : Model) : Yes (asgn r) (seeds 25269) :=
  moveClause r 25269 (sparseMask 0x1c002f903e206ff0913098109d10c8d307d308331433147314f31f532153219340334113683) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 9 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_10_z_9s r 2 h10)
    (cut0_6_z_10s r 2 h12)
    (cut0_2_z_6s r 2 h15)
    (cut9_0_z_up r 0 2 h17)
    (cut9_10_z_up r 0 9)
    (cut9_6_z_10p r 0)
    (cut9_2_z_up r 0 6 h18)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)
    (cut10_6_z_up r 9 10)
    (cut10_2_z_up r 9 6)
    (cut6_0_10_us r 2 h11)
    (cut6_9_10_us r 0 h6)
    (cut6_10_z_9s r 10 h7)
    (cut6_2_10_us r 6 h8)
    (cut2_0_6_us r 2 h14)
    (cut2_9_6_us r 0 h13)
    (cut2_10_6_9s r h5)
    (cut2_6_z_10s r 6 h9)

theorem seed25270 (r : Model) : Yes (asgn r) (seeds 25270) :=
  moveClause r 25270 (sparseMask 0x1c002ff03e207c709130966098109ca09d10c8d3089308f31813185318d31f5321d3221377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_10_z_9s r 2 h8)
    (cut0_7_z_10s r 2 h10)
    (cut0_2_z_7s r 2 h13)
    (cut9_0_z_up r 0 2 h15)
    (cut9_10_z_up r 0 9)
    (cut9_7_z_10p r 0)
    (cut9_2_z_up r 0 7 h16)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)
    (cut10_7_z_up r 9 10)
    (cut10_2_z_up r 9 7)
    (cut7_0_10_us r 2 h9)
    (cut7_9_10_up r 0 h17)
    (cut7_10_z_9p r 10 h18)
    (cut7_2_10_us r 7 h6)
    (cut2_0_7_us r 2 h12)
    (cut2_9_7_us r 0 h11)
    (cut2_10_7_9s r h5)
    (cut2_7_z_10s r 7 h7)

theorem seed25271 (r : Model) : Yes (asgn r) (seeds 25271) :=
  moveClause r 25271 (sparseMask 0x1c0040d04ea07c709130966098109ca09e90c8d308b30913185318d31f5326332a732a937b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h14)
    (cut0_10_z_9s r 3 h9)
    (cut0_7_z_10s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut9_0_z_up r 0 3 h15)
    (cut9_10_z_up r 0 9)
    (cut9_7_z_10p r 0)
    (cut9_3_z_up r 0 7 h16)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)
    (cut10_7_z_up r 9 10)
    (cut10_3_z_up r 9 7)
    (cut7_0_10_us r 3 h10)
    (cut7_9_10_up r 0 h17)
    (cut7_10_z_9p r 10 h18)
    (cut7_3_10_us r 7 h6)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h8)
    (cut3_10_7_9s r h5)
    (cut3_7_z_10s r 7 h7)

theorem seed25272 (r : Model) : Yes (asgn r) (seeds 25272) :=
  moveClause r 25272 (sparseMask 0x1c0051505ec07c709130966098109ca09fd0c8d30bf30c13185318d31f532cf32fb32fd37d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h14)
    (cut0_10_z_9s r 4 h9)
    (cut0_7_z_10s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut9_0_z_up r 0 4 h15)
    (cut9_10_z_up r 0 9)
    (cut9_7_z_10p r 0)
    (cut9_4_z_up r 0 7 h16)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_7_z_up r 9 10)
    (cut10_4_z_up r 9 7)
    (cut7_0_10_us r 4 h10)
    (cut7_9_10_up r 0 h17)
    (cut7_10_z_9p r 10 h18)
    (cut7_4_10_us r 7 h6)
    (cut4_0_7_us r 4 h12)
    (cut4_9_7_us r 0 h8)
    (cut4_10_7_9s r h5)
    (cut4_7_z_10s r 7 h7)

theorem seed25273 (r : Model) : Yes (asgn r) (seeds 25273) :=
  moveClause r 25273 (sparseMask 0x3d01c006ed079e07c70966098109c409ca0c8d31293131313f318d33e333e534073409340f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6963 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6942 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h11)
    (cut0_10_6_9s r h5)
    (cut0_7_6_10s r h8)
    (cut0_6_z_7s r 6 h13)
    (cut9_0_z_up r 0 6 h14)
    (cut9_10_z_up r 0 9)
    (cut9_7_z_10p r 0)
    (cut9_6_z_up r 0 7 h15)
    (cut10_0_z_up r 9 6)
    (cut10_9_z_up r 9 0)
    (cut10_7_z_up r 9 10)
    (cut10_6_z_up r 9 7)
    (cut7_0_10_us r 6 h10)
    (cut7_9_10_up r 0 h16)
    (cut7_10_z_9p r 10 h18)
    (cut7_6_10_us r 7 h6)
    (cut6_0_7_us r 6 h12)
    (cut6_9_7_us r 0 h9)
    (cut6_10_7_9p r h17)
    (cut6_7_z_10s r 7 h7)

theorem seed25274 (r : Model) : Yes (asgn r) (seeds 25274) :=
  moveClause r 25274 (sparseMask 0x51018a01ab01c007c70848086d08ec08f60966096e098109ca0c8d317331b934853489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq7022 r) rfl
  let h7 := neg h (eq6664 r) rfl
  let h8 := neg h (eq6629 r) rfl
  let h9 := neg h (eq215 r) rfl
  let h10 := pos h (eq198 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 0 9 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h7)
    (cut0_10_8_9s r h5)
    (cut0_7_8_10s r h6)
    (cut0_8_z_7s r 8 h8)
    (cut9_0_z_up r 0 8 h11)
    (cut9_10_z_up r 0 9)
    (cut9_7_z_10p r 0)
    (cut9_8_z_up r 0 7 h14)
    (cut10_0_z_up r 9 8)
    (cut10_9_z_up r 9 0)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut7_0_10_8p r h10)
    (cut7_9_10_up r 0 h15)
    (cut7_10_z_9p r 10 h17)
    (cut7_8_10_up r 7 h13)
    (cut8_0_z_us r 7 8 h9)
    (cut8_9_z_up r 7 0 h16)
    (cut8_10_z_9p r 7)
    (cut8_7_z_10p r 7 h12)

theorem seed25275 (r : Model) : Yes (asgn r) (seeds 25275) :=
  moveClause r 25275 (sparseMask 0x1a601c001f102c002d40879091309810a4f0c8d3093309931bb31bf31f532233815) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq363 r) rfl
  fiveTest r.q 0 9 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h12)
    (cut0_10_z_9s r 1 h7)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h11)
    (cut9_0_z_up r 0 1 h14)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_1_z_up r 0 8 h16)
    (cut10_0_z_up r 9 1)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_1_z_up r 9 8)
    (cut8_0_10_up r 1 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_1_10_up r 8 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_9_8_us r 0 h9)
    (cut1_10_8_9s r h5)
    (cut1_8_z_10s r 8 h6)

theorem seed25276 (r : Model) : Yes (asgn r) (seeds 25276) :=
  moveClause r 25276 (sparseMask 0x1a601c0030503ce03e208790913098109d10c8d3095309b31bd31bf31f532253841) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq498 r) rfl
  fiveTest r.q 0 9 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h12)
    (cut0_10_z_9s r 2 h7)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h11)
    (cut9_0_z_up r 0 2 h14)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_2_z_up r 0 8 h16)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_2_z_up r 9 8)
    (cut8_0_10_up r 2 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_2_10_up r 8 h15)
    (cut2_0_8_us r 2 h10)
    (cut2_9_8_us r 0 h9)
    (cut2_10_8_9s r h5)
    (cut2_8_z_10s r 8 h6)

theorem seed25277 (r : Model) : Yes (asgn r) (seeds 25277) :=
  moveClause r 25277 (sparseMask 0x1a601c0041304d604ea08790913098109e90c8d3097309d31bf31f5327b32ab3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq630 r) rfl
  fiveTest r.q 0 9 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 3 0 h12)
    (cut0_10_z_9s r 3 h8)
    (cut0_8_z_10s r 3 h9)
    (cut0_3_z_8s r 3 h11)
    (cut9_0_z_up r 0 3 h14)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_3_z_up r 0 8 h16)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_3_z_up r 9 8)
    (cut8_0_10_up r 3 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_3_10_up r 8 h15)
    (cut3_0_8_us r 3 h10)
    (cut3_9_8_us r 0 h7)
    (cut3_10_8_9s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed25278 (r : Model) : Yes (asgn r) (seeds 25278) :=
  moveClause r 25278 (sparseMask 0x1a601c0051b05d805ec08790913098109fd0c8d30c330c531bf31f532df32ff3881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h12)
    (cut0_10_z_9s r 4 h8)
    (cut0_8_z_10s r 4 h9)
    (cut0_4_z_8s r 4 h11)
    (cut9_0_z_up r 0 4 h14)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_4_z_up r 0 8 h16)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_4_z_up r 9 8)
    (cut8_0_10_up r 4 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_4_10_up r 8 h15)
    (cut4_0_8_us r 4 h10)
    (cut4_9_8_us r 0 h7)
    (cut4_10_8_9s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed25279 (r : Model) : Yes (asgn r) (seeds 25279) :=
  moveClause r 25279 (sparseMask 0x3301a601c0061506be06d0087909810c8d30f330fb30ff336f3371339733993895) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6571 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_5_us r 0 h10)
    (cut0_10_5_9s r h6)
    (cut0_8_5_10s r h8)
    (cut0_5_z_8s r 5 h12)
    (cut9_0_z_up r 0 5 h14)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut9_5_z_up r 0 8 h16)
    (cut10_0_z_up r 9 5)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut10_5_z_up r 9 8)
    (cut8_0_10_up r 5 h13)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)
    (cut8_5_10_up r 8 h15)
    (cut5_0_8_us r 5 h11)
    (cut5_9_8_us r 0 h9)
    (cut5_10_8_9s r h5)
    (cut5_8_z_10s r 8 h7)

end ElevenFiveSAT
