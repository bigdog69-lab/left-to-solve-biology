import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26720 (r : Model) : Yes (asgn r) (seeds 26720) :=
  moveClause r 26720 (sparseMask 0x311047d04ea057f05ec093d094b09810a7d0b110b4131f931fd3201320532093229329532f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 3 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h9)
    (cut2_3_10_us r 4 h11)
    (cut2_9_10_us r 3 h7)
    (cut2_10_z_9s r 10 h12)
    (cut4_2_z_10s r 2 h8)
    (cut4_3_z_us r 2 4 h16)
    (cut4_9_z_us r 2 3 h13)
    (cut4_10_z_9s r 2 h5)
    (cut3_2_z_10s r 4 h10)
    (cut3_4_z_us r 4 2 h15)
    (cut3_9_z_us r 4 3 h14)
    (cut3_10_z_9s r 4 h6)
    (cut9_2_z_10p r 3)
    (cut9_4_z_up r 3 2 h18)
    (cut9_3_z_up r 3 4 h17)
    (cut9_10_z_up r 3 9)
    (cut10_2_z_up r 9 10)
    (cut10_4_z_up r 9 2)
    (cut10_3_z_up r 9 4)
    (cut10_9_z_up r 9 3)

theorem seed26721 (r : Model) : Yes (asgn r) (seeds 26721) :=
  moveClause r 26721 (sparseMask 0x2ff047d057f07c709a909b509cd0a7d0b150b4131533157315b315f318b321d322132a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 2 4 3 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_3_7_us r 4 h15)
    (cut2_10_7_us r 3 h11)
    (cut2_7_z_10s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_3_z_us r 2 4 h20)
    (cut4_10_z_us r 2 3 h17)
    (cut4_7_z_10s r 2 h6)
    (cut3_2_z_7s r 4 h14)
    (cut3_4_z_us r 4 2 h19)
    (cut3_10_z_us r 4 3 h18)
    (cut3_7_z_10s r 4 h8)
    (cut10_2_z_up r 3 7)
    (cut10_4_z_up r 3 2)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h9)
    (cut7_4_10_us r 2 h5)
    (cut7_3_10_us r 4 h7)
    (cut7_10_z_us r 10 3 h16)

theorem seed26722 (r : Model) : Yes (asgn r) (seeds 26722) :=
  moveClause r 26722 (sparseMask 0x30503ce047d04d6057f05d8087909a909b509d00a7d0b150b41319131953199319d31c5322532ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h10)
    (cut2_3_8_us r 4 h12)
    (cut2_10_8_us r 3 h8)
    (cut2_8_z_10s r 8 h7)
    (cut4_2_z_8s r 2 h9)
    (cut4_3_z_us r 2 4 h16)
    (cut4_10_z_us r 2 3 h13)
    (cut4_8_z_10s r 2 h5)
    (cut3_2_z_8s r 4 h11)
    (cut3_4_z_us r 4 2 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_8_z_10s r 4 h6)
    (cut10_2_z_up r 3 8)
    (cut10_4_z_up r 3 2)
    (cut10_3_z_up r 3 4)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h17)
    (cut8_4_10_up r 2 h19)
    (cut8_3_10_up r 4 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed26723 (r : Model) : Yes (asgn r) (seeds 26723) :=
  moveClause r 26723 (sparseMask 0x30b047d057f090f09a909b50a7d0b150b4131c931cd31d131d531f9322932ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  fiveTest r.q 2 4 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_9_us r 2 h10)
    (cut2_3_9_us r 4 h12)
    (cut2_10_9_us r 3 h8)
    (cut2_9_z_10s r 9 h7)
    (cut4_2_z_9s r 2 h9)
    (cut4_3_z_us r 2 4 h16)
    (cut4_10_z_us r 2 3 h13)
    (cut4_9_z_10s r 2 h5)
    (cut3_2_z_9s r 4 h11)
    (cut3_4_z_us r 4 2 h15)
    (cut3_10_z_us r 4 3 h14)
    (cut3_9_z_10s r 4 h6)
    (cut10_2_z_up r 3 9)
    (cut10_4_z_up r 3 2)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)

theorem seed26724 (r : Model) : Yes (asgn r) (seeds 26724) :=
  moveClause r 26724 (sparseMask 0x31103ce059905db068506c1086508d5097d09d00a7d0b4d31c532053209320d321132b332e13373358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6789 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h12)
    (cut2_5_10_us r 4 h10)
    (cut2_8_10_5s r h5)
    (cut2_10_z_8s r 10 h13)
    (cut4_2_z_10s r 2 h11)
    (cut4_5_z_us r 2 4 h16)
    (cut4_8_z_5s r 2 h8)
    (cut4_10_z_8s r 2 h7)
    (cut5_2_z_10s r 4 h9)
    (cut5_4_z_us r 4 2 h18)
    (cut5_8_z_us r 4 5 h14)
    (cut5_10_z_8s r 4 h6)
    (cut8_2_z_10p r 5 h19)
    (cut8_4_z_us r 5 2 h17)
    (cut8_5_z_us r 5 4 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_5_z_up r 8 4)
    (cut10_8_z_up r 8 5)

theorem seed26725 (r : Model) : Yes (asgn r) (seeds 26725) :=
  moveClause r 26725 (sparseMask 0x30503d003e2059905da05ec068506c006d0087308f608fd0957096e0a7d0b4d3199319d31a131a531f132b532ef3383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6790 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_5_8_us r 4 h11)
    (cut2_9_8_5s r h5)
    (cut2_8_z_9s r 8 h9)
    (cut4_2_z_8s r 2 h12)
    (cut4_5_z_us r 2 4 h15)
    (cut4_9_z_5s r 2 h8)
    (cut4_8_z_9s r 2 h7)
    (cut5_2_z_8s r 4 h10)
    (cut5_4_z_us r 4 2 h16)
    (cut5_9_z_us r 4 5 h14)
    (cut5_8_z_9s r 4 h6)
    (cut9_2_z_up r 5 8 h18)
    (cut9_4_z_up r 5 2 h20)
    (cut9_5_z_up r 5 4 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_4_9_up r 2 h19)
    (cut8_5_9_up r 4 h21)
    (cut8_9_z_up r 9 5 h24)

theorem seed26726 (r : Model) : Yes (asgn r) (seeds 26726) :=
  moveClause r 26726 (sparseMask 0x30503ce059905d8068506be0879097109bf09d00a7d0b4d3199319d31a131a5322532b732ff33973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7140 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6791 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_5_8_us r 4 h11)
    (cut2_10_8_5s r h5)
    (cut2_8_z_10s r 8 h9)
    (cut4_2_z_8s r 2 h12)
    (cut4_5_z_us r 2 4 h15)
    (cut4_10_z_5s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut5_2_z_8s r 4 h10)
    (cut5_4_z_us r 4 2 h16)
    (cut5_10_z_us r 4 5 h14)
    (cut5_8_z_10s r 4 h6)
    (cut10_2_z_up r 5 8)
    (cut10_4_z_up r 5 2)
    (cut10_5_z_up r 5 4)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h17)
    (cut8_4_10_up r 2 h18)
    (cut8_5_10_up r 4 h19)
    (cut8_10_z_up r 10 5 h20)

theorem seed26727 (r : Model) : Yes (asgn r) (seeds 26727) :=
  moveClause r 26727 (sparseMask 0x2ff03bd05b105c70609069b06af075b076f078107b1083d0a7d0b5930ef315b315f316b316f32b132b932bb334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6619 r) rfl
  let h14 := neg h (eq6617 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 4 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_7_us r 2 h14)
    (cut2_6_7_us r 4 h12)
    (cut2_5_7_6s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut4_2_z_7s r 2 h13)
    (cut4_6_z_us r 2 4 h19)
    (cut4_5_z_6s r 2 h9)
    (cut4_7_z_5s r 2 h10)
    (cut6_2_z_7s r 4 h11)
    (cut6_4_z_us r 4 2 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_7_z_us r 4 5 h16)
    (cut5_2_6_7s r h5)
    (cut5_4_6_us r 2 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_2_z_us r 5 7 h24)
    (cut7_4_z_us r 5 2 h22)
    (cut7_6_z_us r 5 4 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed26728 (r : Model) : Yes (asgn r) (seeds 26728) :=
  moveClause r 26728 (sparseMask 0x30503d105b105db0609069b06c1075b076f0791086508e30a7d0b5930f93199319d31a931ad32b332b932bb33453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 4 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_6_8_us r 4 h12)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h15)
    (cut4_2_z_8s r 2 h13)
    (cut4_6_z_us r 2 4 h19)
    (cut4_5_z_6s r 2 h9)
    (cut4_8_z_5s r 2 h10)
    (cut6_2_z_8s r 4 h11)
    (cut6_4_z_us r 4 2 h23)
    (cut6_5_z_us r 4 6 h21)
    (cut6_8_z_us r 4 5 h16)
    (cut5_2_6_8s r h5)
    (cut5_4_6_us r 2 h8)
    (cut5_6_z_us r 6 4 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_2_z_us r 5 8 h24)
    (cut8_4_z_us r 5 2 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed26729 (r : Model) : Yes (asgn r) (seeds 26729) :=
  moveClause r 26729 (sparseMask 0x30b03e205b105ec0609069b06d0075b076f079e08fd09610a7d0b59310331d131d531e131e532b532b932bb3349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 4 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h14)
    (cut2_6_9_us r 4 h12)
    (cut2_5_9_6s r h6)
    (cut2_9_z_5s r 9 h15)
    (cut4_2_z_9s r 2 h13)
    (cut4_6_z_us r 2 4 h18)
    (cut4_5_z_6s r 2 h9)
    (cut4_9_z_5s r 2 h10)
    (cut6_2_z_9s r 4 h11)
    (cut6_4_z_us r 4 2 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_9_z_us r 4 5 h16)
    (cut5_2_6_9s r h5)
    (cut5_4_6_us r 2 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut5_9_6_us r 5 h7)
    (cut9_2_z_up r 5 9 h21)
    (cut9_4_z_up r 5 2 h22)
    (cut9_6_z_up r 5 4 h24)
    (cut9_5_z_up r 5 6 h23)

theorem seed26730 (r : Model) : Yes (asgn r) (seeds 26730) :=
  moveClause r 26730 (sparseMask 0x31105b10609069b075b076f097109c70a7d0b59310d320532093215321932b732b932bb334d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6704 r) rfl
  let h14 := neg h (eq6702 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 2 4 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h14)
    (cut2_6_10_us r 4 h12)
    (cut2_5_10_6s r h6)
    (cut2_10_z_5s r 10 h15)
    (cut4_2_z_10s r 2 h13)
    (cut4_6_z_us r 2 4 h18)
    (cut4_5_z_6s r 2 h9)
    (cut4_10_z_5s r 2 h10)
    (cut6_2_z_10s r 4 h11)
    (cut6_4_z_us r 4 2 h20)
    (cut6_5_z_us r 4 6 h19)
    (cut6_10_z_us r 4 5 h16)
    (cut5_2_6_10s r h5)
    (cut5_4_6_us r 2 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut5_10_6_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut10_6_z_up r 5 4)
    (cut10_5_z_up r 5 6)

theorem seed26731 (r : Model) : Yes (asgn r) (seeds 26731) :=
  moveClause r 26731 (sparseMask 0x2ff03d105b105db075b079107bb084b086908e308ef0a7d0b59315b315f316b316f31b131b532bf32db32dd33eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6619 r) rfl
  let h16 := neg h (eq6617 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 4 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h16)
    (cut2_6_7_us r 4 h14)
    (cut2_8_7_6s r h5)
    (cut2_7_z_8s r 7 h12)
    (cut4_2_z_7s r 2 h15)
    (cut4_6_z_us r 2 4 h21)
    (cut4_8_z_6s r 2 h10)
    (cut4_7_z_8s r 2 h9)
    (cut6_2_z_7s r 4 h13)
    (cut6_4_z_us r 4 2 h23)
    (cut6_8_z_us r 4 6 h18)
    (cut6_7_z_8s r 4 h7)
    (cut8_2_z_us r 6 7 h24)
    (cut8_4_z_us r 6 2 h22)
    (cut8_6_z_us r 6 4 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_2_8_us r 7 h11)
    (cut7_4_8_us r 2 h8)
    (cut7_6_8_us r 4 h6)
    (cut7_8_z_us r 8 6 h17)

theorem seed26732 (r : Model) : Yes (asgn r) (seeds 26732) :=
  moveClause r 26732 (sparseMask 0x30b03d003e205b105db05ec075b0791079e086908e308f60909096e0a7d0b5931bd31d131d531e131e532bf32df33f13681) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7276 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6795 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h12)
    (cut2_6_9_us r 4 h10)
    (cut2_8_9_6s r h5)
    (cut2_9_z_8s r 9 h13)
    (cut4_2_z_9s r 2 h11)
    (cut4_6_z_us r 2 4 h16)
    (cut4_8_z_6s r 2 h8)
    (cut4_9_z_8s r 2 h7)
    (cut6_2_z_9s r 4 h9)
    (cut6_4_z_us r 4 2 h18)
    (cut6_8_z_us r 4 6 h14)
    (cut6_9_z_8s r 4 h6)
    (cut8_2_z_9p r 6 h19)
    (cut8_4_z_us r 6 2 h17)
    (cut8_6_z_us r 6 4 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_4_z_up r 8 2 h21)
    (cut9_6_z_up r 8 4 h22)
    (cut9_8_z_up r 8 6 h23)

theorem seed26733 (r : Model) : Yes (asgn r) (seeds 26733) :=
  moveClause r 26733 (sparseMask 0x31103ce05b105db075b0791086908e3097d09d00a7d0b5931c5320532093215321932bf32e133f53693) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6795 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h12)
    (cut2_6_10_us r 4 h10)
    (cut2_8_10_6s r h5)
    (cut2_10_z_8s r 10 h13)
    (cut4_2_z_10s r 2 h11)
    (cut4_6_z_us r 2 4 h16)
    (cut4_8_z_6s r 2 h8)
    (cut4_10_z_8s r 2 h7)
    (cut6_2_z_10s r 4 h9)
    (cut6_4_z_us r 4 2 h18)
    (cut6_8_z_us r 4 6 h14)
    (cut6_10_z_8s r 4 h6)
    (cut8_2_z_10p r 6 h19)
    (cut8_4_z_us r 6 2 h17)
    (cut8_6_z_us r 6 4 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_6_z_up r 8 4)
    (cut10_8_z_up r 8 6)

theorem seed26734 (r : Model) : Yes (asgn r) (seeds 26734) :=
  moveClause r 26734 (sparseMask 0x2ff03e205b105ec075b079e07c108560901096109690a7d0b59315b315f316b316f31e931ed32c132eb32ed33f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6619 r) rfl
  let h16 := neg h (eq6617 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 4 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h16)
    (cut2_6_7_us r 4 h14)
    (cut2_9_7_6s r h5)
    (cut2_7_z_9s r 7 h12)
    (cut4_2_z_7s r 2 h15)
    (cut4_6_z_us r 2 4 h19)
    (cut4_9_z_6s r 2 h10)
    (cut4_7_z_9s r 2 h9)
    (cut6_2_z_7s r 4 h13)
    (cut6_4_z_us r 4 2 h20)
    (cut6_9_z_us r 4 6 h18)
    (cut6_7_z_9s r 4 h7)
    (cut9_2_z_up r 6 7 h21)
    (cut9_4_z_up r 6 2 h22)
    (cut9_6_z_up r 6 4 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_2_9_us r 7 h11)
    (cut7_4_9_us r 2 h8)
    (cut7_6_9_us r 4 h6)
    (cut7_9_z_us r 9 6 h17)

theorem seed26735 (r : Model) : Yes (asgn r) (seeds 26735) :=
  moveClause r 26735 (sparseMask 0x37503a7041f056305b1072f075b097509c70a7d0ad10b59314d31fd3201324f329b329d32a332a532c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6797 r) rfl
  let h6 := neg h (eq6782 r) rfl
  let h7 := neg h (eq6781 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 2 4 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h18)
    (cut2_6_z_us r 3 4 h16)
    (cut2_10_z_6s r 3 h13)
    (cut2_3_z_10s r 3 h12)
    (cut4_2_z_us r 2 3 h20)
    (cut4_6_z_us r 2 4 h15)
    (cut4_10_z_6s r 2 h5)
    (cut4_3_z_10s r 2 h8)
    (cut6_2_z_us r 4 3 h19)
    (cut6_4_z_us r 4 2 h17)
    (cut6_10_z_us r 4 6 h14)
    (cut6_3_z_10s r 4 h6)
    (cut10_2_z_up r 6 3)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)
    (cut10_3_z_up r 6 10)
    (cut3_2_10_us r 3 h11)
    (cut3_4_10_us r 2 h9)
    (cut3_6_10_us r 4 h7)
    (cut3_10_z_6s r 10 h10)

theorem seed26736 (r : Model) : Yes (asgn r) (seeds 26736) :=
  moveClause r 26736 (sparseMask 0x30503ce05b105d8075b078e0879097509c709d00a7d0b593199319d31a931ad322532c332ff340d3671) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_6_8_us r 4 h11)
    (cut2_10_8_6s r h5)
    (cut2_8_z_10s r 8 h9)
    (cut4_2_z_8s r 2 h12)
    (cut4_6_z_us r 2 4 h15)
    (cut4_10_z_6s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut6_2_z_8s r 4 h10)
    (cut6_4_z_us r 4 2 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut6_8_z_10s r 4 h6)
    (cut10_2_z_up r 6 8)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)
    (cut10_8_z_up r 6 10)
    (cut8_2_10_up r 8 h17)
    (cut8_4_10_up r 2 h18)
    (cut8_6_10_up r 4 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed26737 (r : Model) : Yes (asgn r) (seeds 26737) :=
  moveClause r 26737 (sparseMask 0x30b05b1075b090f097509c70a7d0b5931d131d531e131e5322932c3330134113683) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6797 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTest r.q 2 4 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_9_us r 2 h13)
    (cut2_6_9_us r 4 h11)
    (cut2_10_9_6s r h5)
    (cut2_9_z_10s r 9 h9)
    (cut4_2_z_9s r 2 h12)
    (cut4_6_z_us r 2 4 h15)
    (cut4_10_z_6s r 2 h8)
    (cut4_9_z_10s r 2 h7)
    (cut6_2_z_9s r 4 h10)
    (cut6_4_z_us r 4 2 h16)
    (cut6_10_z_us r 4 6 h14)
    (cut6_9_z_10s r 4 h6)
    (cut10_2_z_up r 6 9)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)
    (cut10_9_z_up r 6 10)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)

theorem seed26738 (r : Model) : Yes (asgn r) (seeds 26738) :=
  moveClause r 26738 (sparseMask 0x2f903a703bd040d04c505b105c7072f075b07810807081b083d0a7d0af90b63311b311f312f32553257325d325f364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 7 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h13)
    (cut2_7_6_us r 4 h11)
    (cut2_3_6_7s r h6)
    (cut2_6_z_us r 6 3 h19)
    (cut4_2_z_6s r 2 h12)
    (cut4_7_z_us r 2 4 h15)
    (cut4_3_z_7s r 2 h9)
    (cut4_6_z_us r 2 3 h18)
    (cut7_2_z_us r 4 6 h23)
    (cut7_4_z_us r 4 2 h20)
    (cut7_3_z_us r 4 7 h22)
    (cut7_6_z_us r 4 3 h17)
    (cut3_2_7_6s r h5)
    (cut3_4_7_us r 2 h10)
    (cut3_7_z_us r 7 4 h16)
    (cut3_6_7_us r 3 h8)
    (cut6_2_z_us r 3 6 h24)
    (cut6_4_z_us r 3 2 h21)
    (cut6_7_z_us r 3 4 h14)
    (cut6_3_z_7s r 3 h7)

theorem seed26739 (r : Model) : Yes (asgn r) (seeds 26739) :=
  moveClause r 26739 (sparseMask 0x2f903a703bd05b105c7060f06af06e70781081b082d083d0a7d0b6330e5311b311f312f32af32c532c73351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6587 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h14)
    (cut2_7_6_us r 4 h12)
    (cut2_5_6_7s r h6)
    (cut2_6_z_5s r 6 h15)
    (cut4_2_z_6s r 2 h13)
    (cut4_7_z_us r 2 4 h18)
    (cut4_5_z_7s r 2 h10)
    (cut4_6_z_5s r 2 h11)
    (cut7_2_z_us r 4 6 h23)
    (cut7_4_z_us r 4 2 h21)
    (cut7_5_z_us r 4 7 h20)
    (cut7_6_z_us r 4 5 h19)
    (cut5_2_7_6s r h5)
    (cut5_4_7_us r 2 h9)
    (cut5_7_z_us r 7 4 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_2_z_us r 5 6 h24)
    (cut6_4_z_us r 5 2 h22)
    (cut6_7_z_us r 5 4 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed26740 (r : Model) : Yes (asgn r) (seeds 26740) :=
  moveClause r 26740 (sparseMask 0x30503d105c705db060f06af06c1081b082d084b086508ef0a7d0b6330f93199319d31b131b532b332c532c73357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 4 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_7_8_us r 4 h12)
    (cut2_5_8_7s r h6)
    (cut2_8_z_5s r 8 h15)
    (cut4_2_z_8s r 2 h13)
    (cut4_7_z_us r 2 4 h19)
    (cut4_5_z_7s r 2 h9)
    (cut4_8_z_5s r 2 h10)
    (cut7_2_z_8s r 4 h11)
    (cut7_4_z_us r 4 2 h23)
    (cut7_5_z_us r 4 7 h21)
    (cut7_8_z_us r 4 5 h16)
    (cut5_2_7_8s r h5)
    (cut5_4_7_us r 2 h8)
    (cut5_7_z_us r 7 4 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_2_z_us r 5 8 h24)
    (cut8_4_z_us r 5 2 h22)
    (cut8_7_z_us r 5 4 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed26741 (r : Model) : Yes (asgn r) (seeds 26741) :=
  moveClause r 26741 (sparseMask 0x30b03e205c705ec060f06af06d0081b082d085608fd09690a7d0b63310331d131d531e931ed32b532c532c7335b37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 4 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h14)
    (cut2_7_9_us r 4 h12)
    (cut2_5_9_7s r h6)
    (cut2_9_z_5s r 9 h15)
    (cut4_2_z_9s r 2 h13)
    (cut4_7_z_us r 2 4 h18)
    (cut4_5_z_7s r 2 h9)
    (cut4_9_z_5s r 2 h10)
    (cut7_2_z_9s r 4 h11)
    (cut7_4_z_us r 4 2 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_9_z_us r 4 5 h16)
    (cut5_2_7_9s r h5)
    (cut5_4_7_us r 2 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_9_7_us r 5 h7)
    (cut9_2_z_up r 5 9 h21)
    (cut9_4_z_up r 5 2 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut9_5_z_up r 5 7 h23)

theorem seed26742 (r : Model) : Yes (asgn r) (seeds 26742) :=
  moveClause r 26742 (sparseMask 0x31105c7060f06af081b082d097109cd0a7d0b63310d32053209321d322132b732c532c7335f37873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6704 r) rfl
  let h14 := neg h (eq6702 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 2 4 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h14)
    (cut2_7_10_us r 4 h12)
    (cut2_5_10_7s r h6)
    (cut2_10_z_5s r 10 h15)
    (cut4_2_z_10s r 2 h13)
    (cut4_7_z_us r 2 4 h18)
    (cut4_5_z_7s r 2 h9)
    (cut4_10_z_5s r 2 h10)
    (cut7_2_z_10s r 4 h11)
    (cut7_4_z_us r 4 2 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_10_z_us r 4 5 h16)
    (cut5_2_7_10s r h5)
    (cut5_4_7_us r 2 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut10_7_z_up r 5 4)
    (cut10_5_z_up r 5 7)

theorem seed26743 (r : Model) : Yes (asgn r) (seeds 26743) :=
  moveClause r 26743 (sparseMask 0x30503d105c705db06ed07810791081b083d084b086908ef0a7d0b6331393199319d31b131b532bf32c932cb33df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 4 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_7_8_us r 4 h12)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h15)
    (cut4_2_z_8s r 2 h13)
    (cut4_7_z_us r 2 4 h19)
    (cut4_6_z_7s r 2 h9)
    (cut4_8_z_6s r 2 h10)
    (cut7_2_z_8s r 4 h11)
    (cut7_4_z_us r 4 2 h23)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h16)
    (cut6_2_7_8s r h5)
    (cut6_4_7_us r 2 h8)
    (cut6_7_z_us r 7 4 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_2_z_us r 6 8 h24)
    (cut8_4_z_us r 6 2 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed26744 (r : Model) : Yes (asgn r) (seeds 26744) :=
  moveClause r 26744 (sparseMask 0x30b03d003e205c705db05ec081b084b0856086d08ef08f609090968096e0a7d0b6331bd31d131d531e931ed32cd32df377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h11)
    (cut2_7_9_us r 4 h9)
    (cut2_8_9_7s r h5)
    (cut2_9_z_8s r 9 h12)
    (cut4_2_z_9s r 2 h10)
    (cut4_7_z_us r 2 4 h15)
    (cut4_8_z_7s r 2 h7)
    (cut4_9_z_8s r 2 h6)
    (cut7_2_z_9s r 4 h8)
    (cut7_4_z_us r 4 2 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_9_z_8p r 4 h23)
    (cut8_2_z_9p r 7 h18)
    (cut8_4_z_us r 7 2 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut9_2_z_up r 8 9 h19)
    (cut9_4_z_up r 8 2 h20)
    (cut9_7_z_up r 8 4 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed26745 (r : Model) : Yes (asgn r) (seeds 26745) :=
  moveClause r 26745 (sparseMask 0x31103ce05c705db081b084b086d08ef097d09cc09d00a7d0b6331c532053209321d322132cd32e1378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h11)
    (cut2_7_10_us r 4 h9)
    (cut2_8_10_7s r h5)
    (cut2_10_z_8s r 10 h12)
    (cut4_2_z_10s r 2 h10)
    (cut4_7_z_us r 2 4 h15)
    (cut4_8_z_7s r 2 h7)
    (cut4_10_z_8s r 2 h6)
    (cut7_2_z_10s r 4 h8)
    (cut7_4_z_us r 4 2 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_10_z_8p r 4 h19)
    (cut8_2_z_10p r 7 h18)
    (cut8_4_z_us r 7 2 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed26746 (r : Model) : Yes (asgn r) (seeds 26746) :=
  moveClause r 26746 (sparseMask 0x2f903bd03e205c705ec06f9079e081b0856090509690a7d0b63311b311f312f31e131e532cf32e732e933e333f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6587 r) rfl
  let h16 := neg h (eq6585 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 4 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_6_us r 2 h16)
    (cut2_7_6_us r 4 h14)
    (cut2_9_6_7s r h5)
    (cut2_6_z_9s r 6 h13)
    (cut4_2_z_6s r 2 h15)
    (cut4_7_z_us r 2 4 h18)
    (cut4_9_z_7s r 2 h11)
    (cut4_6_z_9s r 2 h10)
    (cut7_2_z_us r 4 6 h20)
    (cut7_4_z_us r 4 2 h19)
    (cut7_9_z_us r 4 7 h17)
    (cut7_6_z_9s r 4 h6)
    (cut9_2_z_up r 7 6 h21)
    (cut9_4_z_up r 7 2 h22)
    (cut9_7_z_up r 7 4 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_2_9_us r 6 h12)
    (cut6_4_9_us r 2 h9)
    (cut6_7_9_us r 4 h7)
    (cut6_9_z_7s r 9 h8)

theorem seed26747 (r : Model) : Yes (asgn r) (seeds 26747) :=
  moveClause r 26747 (sparseMask 0x30503d003e205c705da05ec081b084a0856087308ee08f609050969096e0a7d0b633199319d31b131b531f132cf32ef3767) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h12)
    (cut2_7_8_us r 4 h10)
    (cut2_9_8_7s r h5)
    (cut2_8_z_9s r 8 h8)
    (cut4_2_z_8s r 2 h11)
    (cut4_7_z_us r 2 4 h14)
    (cut4_9_z_7s r 2 h7)
    (cut4_8_z_9s r 2 h6)
    (cut7_2_z_8s r 4 h9)
    (cut7_4_z_us r 4 2 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_8_z_9p r 4 h22)
    (cut9_2_z_up r 7 8 h17)
    (cut9_4_z_up r 7 2 h19)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_2_9_up r 8 h16)
    (cut8_4_9_up r 2 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed26748 (r : Model) : Yes (asgn r) (seeds 26748) :=
  moveClause r 26748 (sparseMask 0x31105c705ec081b085609050969098109ca0a7d0b6331f932053209321d322132cf32f13791) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 4 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h11)
    (cut2_7_10_us r 4 h9)
    (cut2_9_10_7s r h5)
    (cut2_10_z_9s r 10 h12)
    (cut4_2_z_10s r 2 h10)
    (cut4_7_z_us r 2 4 h14)
    (cut4_9_z_7s r 2 h7)
    (cut4_10_z_9s r 2 h6)
    (cut7_2_z_10s r 4 h8)
    (cut7_4_z_us r 4 2 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_10_z_9p r 4 h18)
    (cut9_2_z_10p r 7)
    (cut9_4_z_up r 7 2 h16)
    (cut9_7_z_up r 7 4 h17)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_4_z_up r 9 2)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed26749 (r : Model) : Yes (asgn r) (seeds 26749) :=
  moveClause r 26749 (sparseMask 0x37503bd041f056305c707f3081b097909cd0a7d0ad10b63318b31fd32013265329b329d32a732a932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 2 4 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h18)
    (cut2_7_z_us r 3 4 h16)
    (cut2_10_z_7s r 3 h13)
    (cut2_3_z_10s r 3 h12)
    (cut4_2_z_us r 2 3 h20)
    (cut4_7_z_us r 2 4 h15)
    (cut4_10_z_7s r 2 h5)
    (cut4_3_z_10s r 2 h8)
    (cut7_2_z_us r 4 3 h19)
    (cut7_4_z_us r 4 2 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut7_3_z_10s r 4 h6)
    (cut10_2_z_up r 7 3)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)
    (cut10_3_z_up r 7 10)
    (cut3_2_10_us r 3 h11)
    (cut3_4_10_us r 2 h9)
    (cut3_7_10_us r 4 h7)
    (cut3_10_z_7s r 10 h10)

theorem seed26750 (r : Model) : Yes (asgn r) (seeds 26750) :=
  moveClause r 26750 (sparseMask 0x2f903bd05c706ff081b097909cd0a7d0b63311b311f312f3215321932d132f732f933e734073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6587 r) rfl
  let h16 := neg h (eq6585 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 4 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_6_us r 2 h16)
    (cut2_7_6_us r 4 h14)
    (cut2_10_6_7s r h5)
    (cut2_6_z_10s r 6 h13)
    (cut4_2_z_6s r 2 h15)
    (cut4_7_z_us r 2 4 h18)
    (cut4_10_z_7s r 2 h11)
    (cut4_6_z_10s r 2 h10)
    (cut7_2_z_us r 4 6 h20)
    (cut7_4_z_us r 4 2 h19)
    (cut7_10_z_us r 4 7 h17)
    (cut7_6_z_10s r 4 h6)
    (cut10_2_z_up r 7 6)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_us r 6 h12)
    (cut6_4_10_us r 2 h9)
    (cut6_7_10_us r 4 h7)
    (cut6_10_z_7s r 10 h8)

theorem seed26751 (r : Model) : Yes (asgn r) (seeds 26751) :=
  moveClause r 26751 (sparseMask 0x30b05c7081b090f0966097909cd0a7d0b6331d131d531e931ed322932d13301377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 4 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_9_us r 2 h12)
    (cut2_7_9_us r 4 h10)
    (cut2_10_9_7s r h5)
    (cut2_9_z_10s r 9 h8)
    (cut4_2_z_9s r 2 h11)
    (cut4_7_z_us r 2 4 h14)
    (cut4_10_z_7s r 2 h7)
    (cut4_9_z_10s r 2 h6)
    (cut7_2_z_9s r 4 h9)
    (cut7_4_z_us r 4 2 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_9_z_10p r 4 h16)
    (cut10_2_z_up r 7 9)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed26752 (r : Model) : Yes (asgn r) (seeds 26752) :=
  moveClause r 26752 (sparseMask 0x2f903a703d1041304d905b105db072f075b079108b308c508e30a7d0af90b6b311b311f3139326b326d3273327536613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 8 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h13)
    (cut2_8_6_us r 4 h11)
    (cut2_3_6_8s r h6)
    (cut2_6_z_us r 6 3 h19)
    (cut4_2_z_6s r 2 h12)
    (cut4_8_z_us r 2 4 h15)
    (cut4_3_z_8s r 2 h9)
    (cut4_6_z_us r 2 3 h18)
    (cut8_2_z_us r 4 6 h23)
    (cut8_4_z_us r 4 2 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_6_z_us r 4 3 h17)
    (cut3_2_8_6s r h5)
    (cut3_4_8_us r 2 h10)
    (cut3_8_z_us r 8 4 h16)
    (cut3_6_8_us r 3 h8)
    (cut6_2_z_us r 3 6 h24)
    (cut6_4_z_us r 3 2 h21)
    (cut6_8_z_us r 3 4 h14)
    (cut6_3_z_8s r 3 h7)

theorem seed26753 (r : Model) : Yes (asgn r) (seeds 26753) :=
  moveClause r 26753 (sparseMask 0x2ff03bd03d1041304d905c705db07f3081b084b08b308c508ef0a7d0b030b6b315b315f3177326b326d3277327937573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 4 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_8_7_us r 4 h11)
    (cut2_3_7_8s r h6)
    (cut2_7_z_us r 7 3 h19)
    (cut4_2_z_7s r 2 h12)
    (cut4_8_z_us r 2 4 h15)
    (cut4_3_z_8s r 2 h9)
    (cut4_7_z_us r 2 3 h18)
    (cut8_2_z_us r 4 7 h23)
    (cut8_4_z_us r 4 2 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut8_7_z_us r 4 3 h17)
    (cut3_2_8_7s r h5)
    (cut3_4_8_us r 2 h10)
    (cut3_8_z_us r 8 4 h16)
    (cut3_7_8_us r 3 h8)
    (cut7_2_z_us r 3 7 h24)
    (cut7_4_z_us r 3 2 h21)
    (cut7_8_z_us r 3 4 h14)
    (cut7_3_z_8s r 3 h7)

theorem seed26754 (r : Model) : Yes (asgn r) (seeds 26754) :=
  moveClause r 26754 (sparseMask 0x30b03d003e2041304d904ea05db05ec08b308c508f6092f094b096e0a7d0b110b6b31d131d531f1326b326d327b382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h12)
    (cut2_8_9_us r 4 h10)
    (cut2_3_9_8s r h6)
    (cut2_9_z_us r 9 3 h14)
    (cut4_2_z_9s r 2 h11)
    (cut4_8_z_us r 2 4 h15)
    (cut4_3_z_8s r 2 h8)
    (cut4_9_z_us r 2 3 h13)
    (cut8_2_z_9p r 4 h19)
    (cut8_4_z_us r 4 2 h17)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut3_2_8_9s r h5)
    (cut3_4_8_us r 2 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut3_9_8_us r 3 h7)
    (cut9_2_z_up r 3 9 h20)
    (cut9_4_z_up r 3 2 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut9_3_z_up r 3 8 h21)

theorem seed26755 (r : Model) : Yes (asgn r) (seeds 26755) :=
  moveClause r 26755 (sparseMask 0x31103ce041304d905db08b308c5099d09b509d00a7d0b150b6b320532093225326b326d327d38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 8 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h12)
    (cut2_8_10_us r 4 h10)
    (cut2_3_10_8s r h6)
    (cut2_10_z_us r 10 3 h14)
    (cut4_2_z_10s r 2 h11)
    (cut4_8_z_us r 2 4 h15)
    (cut4_3_z_8s r 2 h8)
    (cut4_10_z_us r 2 3 h13)
    (cut8_2_z_10p r 4 h19)
    (cut8_4_z_us r 4 2 h17)
    (cut8_3_z_us r 4 8 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut3_2_8_10s r h5)
    (cut3_4_8_us r 2 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut3_10_8_us r 3 h7)
    (cut10_2_z_up r 3 10)
    (cut10_4_z_up r 3 2)
    (cut10_8_z_up r 3 4)
    (cut10_3_z_up r 3 8)

theorem seed26756 (r : Model) : Yes (asgn r) (seeds 26756) :=
  moveClause r 26756 (sparseMask 0x2f903a703d105b105db061506c106e7079108c508d508e30a7d0b6b30e5311b311f313932af32d332d5336333653669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq6587 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1124 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h14)
    (cut2_8_6_us r 4 h12)
    (cut2_5_6_8s r h6)
    (cut2_6_z_5s r 6 h15)
    (cut4_2_z_6s r 2 h13)
    (cut4_8_z_us r 2 4 h18)
    (cut4_5_z_8s r 2 h10)
    (cut4_6_z_5s r 2 h11)
    (cut8_2_z_us r 4 6 h23)
    (cut8_4_z_us r 4 2 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut8_6_z_us r 4 5 h19)
    (cut5_2_8_6s r h5)
    (cut5_4_8_us r 2 h9)
    (cut5_8_z_us r 8 4 h17)
    (cut5_6_8_us r 5 h8)
    (cut6_2_z_us r 5 6 h24)
    (cut6_4_z_us r 5 2 h22)
    (cut6_8_z_us r 5 4 h16)
    (cut6_5_z_8s r 5 h7)

theorem seed26757 (r : Model) : Yes (asgn r) (seeds 26757) :=
  moveClause r 26757 (sparseMask 0x30b03d003e205db05ec061506c106d008c508d508f608fd096e0a7d0b6b310331d131d531f132b532d332d5336f38373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h13)
    (cut2_8_9_us r 4 h11)
    (cut2_5_9_8s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut4_2_z_9s r 2 h12)
    (cut4_8_z_us r 2 4 h16)
    (cut4_5_z_8s r 2 h9)
    (cut4_9_z_5s r 2 h10)
    (cut8_2_z_9p r 4 h19)
    (cut8_4_z_us r 4 2 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut5_2_8_9s r h5)
    (cut5_4_8_us r 2 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_2_z_up r 5 9 h20)
    (cut9_4_z_up r 5 2 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed26758 (r : Model) : Yes (asgn r) (seeds 26758) :=
  moveClause r 26758 (sparseMask 0x31103ce05db061506c108c508d5097109d00a7d0b6b310d32053209322532b732d332d53373384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h13)
    (cut2_8_10_us r 4 h11)
    (cut2_5_10_8s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut4_2_z_10s r 2 h12)
    (cut4_8_z_us r 2 4 h16)
    (cut4_5_z_8s r 2 h9)
    (cut4_10_z_5s r 2 h10)
    (cut8_2_z_10p r 4 h19)
    (cut8_4_z_us r 4 2 h18)
    (cut8_5_z_us r 4 8 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut5_2_8_10s r h5)
    (cut5_4_8_us r 2 h8)
    (cut5_8_z_us r 8 4 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut10_8_z_up r 5 4)
    (cut10_5_z_up r 5 8)

theorem seed26759 (r : Model) : Yes (asgn r) (seeds 26759) :=
  moveClause r 26759 (sparseMask 0x30b03bc03d003e205db05ec07bb084b085608c508ef08f609050968096e0a7d0b6b318131d131d531f132cf32db32dd383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h11)
    (cut2_8_9_us r 4 h9)
    (cut2_7_9_8s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut4_2_z_9s r 2 h10)
    (cut4_8_z_us r 2 4 h14)
    (cut4_7_z_8s r 2 h7)
    (cut4_9_z_7s r 2 h8)
    (cut8_2_z_9p r 4 h18)
    (cut8_4_z_us r 4 2 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut7_2_8_9p r h17)
    (cut7_4_8_us r 2 h6)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_2_z_up r 7 9 h19)
    (cut9_4_z_up r 7 2 h20)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed26760 (r : Model) : Yes (asgn r) (seeds 26760) :=
  moveClause r 26760 (sparseMask 0x37503d103e2041904d804ea056305db05ec08a108c508f60909096e0a7d0ad10b6b31bd31c931cd327b32833285329332df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h16)
    (cut2_8_z_us r 3 4 h14)
    (cut2_9_z_8s r 3 h12)
    (cut2_3_z_9s r 3 h11)
    (cut4_2_z_us r 2 3 h18)
    (cut4_8_z_us r 2 4 h13)
    (cut4_9_z_8s r 2 h5)
    (cut4_3_z_9s r 2 h7)
    (cut8_2_z_us r 4 3 h17)
    (cut8_4_z_us r 4 2 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_3_z_9p r 4 h20)
    (cut9_2_z_up r 8 3 h19)
    (cut9_4_z_up r 8 2 h22)
    (cut9_8_z_up r 8 4 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_2_9_us r 3 h10)
    (cut3_4_9_us r 2 h8)
    (cut3_8_9_us r 4 h6)
    (cut3_9_z_8s r 9 h9)

theorem seed26761 (r : Model) : Yes (asgn r) (seeds 26761) :=
  moveClause r 26761 (sparseMask 0x2ff03d103e205db05ec07c1084a085608c508ee08f609090968096e0a7d0b6b315b315f317731e931ed32df32eb32ed3767) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7391 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_8_7_us r 4 h11)
    (cut2_9_7_8s r h5)
    (cut2_7_z_9s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_8_z_us r 2 4 h14)
    (cut4_9_z_8s r 2 h8)
    (cut4_7_z_9s r 2 h7)
    (cut8_2_z_us r 4 7 h16)
    (cut8_4_z_us r 4 2 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut8_7_z_9p r 4 h19)
    (cut9_2_z_up r 8 7 h17)
    (cut9_4_z_up r 8 2 h18)
    (cut9_8_z_up r 8 4 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_2_9_us r 7 h9)
    (cut7_4_9_us r 2 h6)
    (cut7_8_9_up r 4 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed26762 (r : Model) : Yes (asgn r) (seeds 26762) :=
  moveClause r 26762 (sparseMask 0x31103ce05db05ec08c508f60909096e09810a7d0b6b31f932053209322532df32f13855) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h10)
    (cut2_8_10_us r 4 h8)
    (cut2_9_10_8s r h5)
    (cut2_10_z_9s r 10 h11)
    (cut4_2_z_10s r 2 h9)
    (cut4_8_z_us r 2 4 h12)
    (cut4_9_z_8s r 2 h7)
    (cut4_10_z_9s r 2 h6)
    (cut8_2_z_10p r 4 h14)
    (cut8_4_z_us r 4 2 h13)
    (cut8_9_z_up r 4 8 h17)
    (cut8_10_z_9p r 4)
    (cut9_2_z_10p r 8)
    (cut9_4_z_up r 8 2 h15)
    (cut9_8_z_up r 8 4 h16)
    (cut9_10_z_up r 8 9)
    (cut10_2_z_up r 9 10)
    (cut10_4_z_up r 9 2)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)

theorem seed26763 (r : Model) : Yes (asgn r) (seeds 26763) :=
  moveClause r 26763 (sparseMask 0x37503d1041f04d6056305db08a108c5097d09d00a7d0ad10b6b31c531fd3201327d329b329d32ab32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h16)
    (cut2_8_z_us r 3 4 h14)
    (cut2_10_z_8s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut4_2_z_us r 2 3 h18)
    (cut4_8_z_us r 2 4 h13)
    (cut4_10_z_8s r 2 h5)
    (cut4_3_z_10s r 2 h7)
    (cut8_2_z_us r 4 3 h17)
    (cut8_4_z_us r 4 2 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_3_z_10p r 4 h19)
    (cut10_2_z_up r 8 3)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)
    (cut10_3_z_up r 8 10)
    (cut3_2_10_us r 3 h10)
    (cut3_4_10_us r 2 h8)
    (cut3_8_10_us r 4 h6)
    (cut3_10_z_8s r 10 h9)

theorem seed26764 (r : Model) : Yes (asgn r) (seeds 26764) :=
  moveClause r 26764 (sparseMask 0x2ff03d105db07c7084808c508ec097d09cc09d00a7d0b6b315b315f3177321d322132e132fb32fd3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_8_7_us r 4 h11)
    (cut2_10_7_8s r h5)
    (cut2_7_z_10s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_8_z_us r 2 4 h14)
    (cut4_10_z_8s r 2 h8)
    (cut4_7_z_10s r 2 h7)
    (cut8_2_z_us r 4 7 h16)
    (cut8_4_z_us r 4 2 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h17)
    (cut10_2_z_up r 8 7)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h9)
    (cut7_4_10_us r 2 h6)
    (cut7_8_10_up r 4 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed26765 (r : Model) : Yes (asgn r) (seeds 26765) :=
  moveClause r 26765 (sparseMask 0x30b03d005db08c5090f097d09d00a7d0b6b31d131d531f1322932e133013841) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_9_us r 2 h11)
    (cut2_8_9_us r 4 h9)
    (cut2_10_9_8s r h5)
    (cut2_9_z_10s r 9 h8)
    (cut4_2_z_9s r 2 h10)
    (cut4_8_z_us r 2 4 h12)
    (cut4_10_z_8s r 2 h7)
    (cut4_9_z_10s r 2 h6)
    (cut8_2_z_9p r 4 h14)
    (cut8_4_z_us r 4 2 h13)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_2_z_up r 8 9)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed26766 (r : Model) : Yes (asgn r) (seeds 26766) :=
  moveClause r 26766 (sparseMask 0x2f903a703e2041904ea05b105ec072f075b079e093d094b09610a7d0af90b71311b311f314332833285328b328d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 4 9 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h13)
    (cut2_9_6_us r 4 h11)
    (cut2_3_6_9s r h6)
    (cut2_6_z_us r 6 3 h18)
    (cut4_2_z_6s r 2 h12)
    (cut4_9_z_us r 2 4 h15)
    (cut4_3_z_9s r 2 h9)
    (cut4_6_z_us r 2 3 h17)
    (cut9_2_z_up r 4 6 h21)
    (cut9_4_z_up r 4 2 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut9_6_z_up r 4 3 h24)
    (cut3_2_9_6s r h5)
    (cut3_4_9_us r 2 h10)
    (cut3_9_z_us r 9 4 h16)
    (cut3_6_9_us r 3 h8)
    (cut6_2_z_us r 3 6 h20)
    (cut6_4_z_us r 3 2 h19)
    (cut6_9_z_us r 3 4 h14)
    (cut6_3_z_9s r 3 h7)

theorem seed26767 (r : Model) : Yes (asgn r) (seeds 26767) :=
  moveClause r 26767 (sparseMask 0x2ff03bd03e2041904ea05c705ec07f3081b0856093d094b09690a7d0b030b71315b315f318132833285328f3291376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 4 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_9_7_us r 4 h11)
    (cut2_3_7_9s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut4_2_z_7s r 2 h12)
    (cut4_9_z_us r 2 4 h15)
    (cut4_3_z_9s r 2 h9)
    (cut4_7_z_us r 2 3 h17)
    (cut9_2_z_up r 4 7 h21)
    (cut9_4_z_up r 4 2 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut9_7_z_up r 4 3 h24)
    (cut3_2_9_7s r h5)
    (cut3_4_9_us r 2 h10)
    (cut3_9_z_us r 9 4 h16)
    (cut3_7_9_us r 3 h8)
    (cut7_2_z_us r 3 7 h20)
    (cut7_4_z_us r 3 2 h19)
    (cut7_9_z_us r 3 4 h14)
    (cut7_3_z_9s r 3 h7)

theorem seed26768 (r : Model) : Yes (asgn r) (seeds 26768) :=
  moveClause r 26768 (sparseMask 0x30503d103e2041904d804ea05db05ec08a108c508f6093d094b096e0a7d0b0b0b713199319d31bd328332853293382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 9 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h12)
    (cut2_9_8_us r 4 h10)
    (cut2_3_8_9s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut4_2_z_8s r 2 h11)
    (cut4_9_z_us r 2 4 h13)
    (cut4_3_z_9s r 2 h8)
    (cut4_8_z_us r 2 3 h15)
    (cut9_2_z_up r 4 8 h19)
    (cut9_4_z_up r 4 2 h22)
    (cut9_3_z_up r 4 9 h21)
    (cut9_8_z_up r 4 3 h23)
    (cut3_2_9_8s r h5)
    (cut3_4_9_us r 2 h9)
    (cut3_9_z_us r 9 4 h14)
    (cut3_8_9_us r 3 h7)
    (cut8_2_z_us r 3 8 h18)
    (cut8_4_z_us r 3 2 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut8_3_z_9p r 3 h20)

theorem seed26769 (r : Model) : Yes (asgn r) (seeds 26769) :=
  moveClause r 26769 (sparseMask 0x311041904ea05ec093d094b099d09b50a7d0b150b7132053209322932833285329538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h12)
    (cut2_9_10_us r 4 h10)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h14)
    (cut4_2_z_10s r 2 h11)
    (cut4_9_z_us r 2 4 h15)
    (cut4_3_z_9s r 2 h8)
    (cut4_10_z_us r 2 3 h13)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h18)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut3_2_9_10s r h5)
    (cut3_4_9_us r 2 h9)
    (cut3_9_z_us r 9 4 h16)
    (cut3_10_9_us r 3 h7)
    (cut10_2_z_up r 3 10)
    (cut10_4_z_up r 3 2)
    (cut10_9_z_up r 3 4)
    (cut10_3_z_up r 3 9)

theorem seed26770 (r : Model) : Yes (asgn r) (seeds 26770) :=
  moveClause r 26770 (sparseMask 0x2f903a703e205b105ec061b06d006e7079e094b095709610a7d0b7130e5311b311f314332af32e332e533773379367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6605 r) rfl
  let h13 := neg h (eq6587 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 4 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h14)
    (cut2_9_6_us r 4 h12)
    (cut2_5_6_9s r h6)
    (cut2_6_z_5s r 6 h15)
    (cut4_2_z_6s r 2 h13)
    (cut4_9_z_us r 2 4 h18)
    (cut4_5_z_9s r 2 h10)
    (cut4_6_z_5s r 2 h11)
    (cut9_2_z_up r 4 6 h21)
    (cut9_4_z_up r 4 2 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut9_6_z_up r 4 5 h24)
    (cut5_2_9_6s r h5)
    (cut5_4_9_us r 2 h9)
    (cut5_9_z_us r 9 4 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_2_z_us r 5 6 h20)
    (cut6_4_z_us r 5 2 h19)
    (cut6_9_z_us r 5 4 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed26771 (r : Model) : Yes (asgn r) (seeds 26771) :=
  moveClause r 26771 (sparseMask 0x30503d103e205db05ec061b06c006d0086508f6094b0957096e0a7d0b7130f93199319d31bd32b332e332e5338338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_9_8_us r 4 h11)
    (cut2_5_8_9s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut4_2_z_8s r 2 h12)
    (cut4_9_z_us r 2 4 h16)
    (cut4_5_z_9s r 2 h9)
    (cut4_8_z_5s r 2 h10)
    (cut9_2_z_up r 4 8 h19)
    (cut9_4_z_up r 4 2 h20)
    (cut9_5_z_up r 4 9 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut5_2_9_8s r h5)
    (cut5_4_9_us r 2 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_2_z_us r 5 8 h18)
    (cut8_4_z_us r 5 2 h17)
    (cut8_9_z_up r 5 4 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed26772 (r : Model) : Yes (asgn r) (seeds 26772) :=
  moveClause r 26772 (sparseMask 0x31105ec061b06d0094b095709710a7d0b71310d32053209322932b732e332e5338738bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 4 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h13)
    (cut2_9_10_us r 4 h11)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut4_2_z_10s r 2 h12)
    (cut4_9_z_us r 2 4 h16)
    (cut4_5_z_9s r 2 h9)
    (cut4_10_z_5s r 2 h10)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h17)
    (cut9_5_z_up r 4 9 h18)
    (cut9_10_z_up r 4 5)
    (cut5_2_9_10s r h5)
    (cut5_4_9_us r 2 h8)
    (cut5_9_z_us r 9 4 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)

theorem seed26773 (r : Model) : Yes (asgn r) (seeds 26773) :=
  moveClause r 26773 (sparseMask 0x30503d103e205db05ec06f90790079e086908f6094b0961096e0a7d0b7131393199319d31bd32bf32e732e933ff383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_9_8_us r 4 h11)
    (cut2_6_8_9s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut4_2_z_8s r 2 h12)
    (cut4_9_z_us r 2 4 h16)
    (cut4_6_z_9s r 2 h9)
    (cut4_8_z_6s r 2 h10)
    (cut9_2_z_up r 4 8 h19)
    (cut9_4_z_up r 4 2 h20)
    (cut9_6_z_up r 4 9 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut6_2_9_8s r h5)
    (cut6_4_9_us r 2 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_2_z_us r 6 8 h18)
    (cut8_4_z_us r 6 2 h17)
    (cut8_9_z_up r 6 4 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed26774 (r : Model) : Yes (asgn r) (seeds 26774) :=
  moveClause r 26774 (sparseMask 0x31105ec06f9079e094b096109750a7d0b71314d32053209322932c332e732e9340338c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 4 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h13)
    (cut2_9_10_us r 4 h11)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut4_2_z_10s r 2 h12)
    (cut4_9_z_us r 2 4 h16)
    (cut4_6_z_9s r 2 h9)
    (cut4_10_z_6s r 2 h10)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut6_2_9_10s r h5)
    (cut6_4_9_us r 2 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_2_z_up r 6 10)
    (cut10_4_z_up r 6 2)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed26775 (r : Model) : Yes (asgn r) (seeds 26775) :=
  moveClause r 26775 (sparseMask 0x31103b805ec07c10856094b0969097909ca0a7d0b71318b32053209322932d132eb32ed38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 4 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h11)
    (cut2_9_10_us r 4 h9)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h12)
    (cut4_2_z_10s r 2 h10)
    (cut4_9_z_us r 2 4 h14)
    (cut4_7_z_9s r 2 h7)
    (cut4_10_z_7s r 2 h8)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h16)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut7_2_9_10p r h15)
    (cut7_4_9_us r 2 h6)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_2_z_up r 7 10)
    (cut10_4_z_up r 7 2)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed26776 (r : Model) : Yes (asgn r) (seeds 26776) :=
  moveClause r 26776 (sparseMask 0x2ff03d003e205da05ec07bb084a0856087308ee08f6094b0968096e0a7d0b71315b315f318131b131b532db32dd32ef377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_9_7_us r 4 h11)
    (cut2_8_7_9s r h5)
    (cut2_7_z_8s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_9_z_us r 2 4 h14)
    (cut4_8_z_9s r 2 h6)
    (cut4_7_z_8s r 2 h8)
    (cut9_2_z_up r 4 7 h16)
    (cut9_4_z_up r 4 2 h18)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h20)
    (cut8_2_9_up r 7 h15)
    (cut8_4_9_up r 2 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_2_8_us r 7 h9)
    (cut7_4_8_us r 2 h7)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed26777 (r : Model) : Yes (asgn r) (seeds 26777) :=
  moveClause r 26777 (sparseMask 0x31105da05ec087308f6094b096e097d0a7d0b7131c532053209322932e132ef38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h10)
    (cut2_9_10_us r 4 h8)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h11)
    (cut4_2_z_10s r 2 h9)
    (cut4_9_z_us r 2 4 h12)
    (cut4_8_z_9s r 2 h6)
    (cut4_10_z_8s r 2 h7)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_2_9_10p r )
    (cut8_4_9_up r 2 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed26778 (r : Model) : Yes (asgn r) (seeds 26778) :=
  moveClause r 26778 (sparseMask 0x37503e2041f056305ec092f094b09810a7d0ad10b7131f931fd32013295329b329d32ad32f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h15)
    (cut2_9_z_us r 3 4 h14)
    (cut2_10_z_9s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut4_2_z_us r 2 3 h16)
    (cut4_9_z_us r 2 4 h13)
    (cut4_10_z_9s r 2 h5)
    (cut4_3_z_10s r 2 h7)
    (cut9_2_z_up r 4 3 h17)
    (cut9_4_z_up r 4 2 h18)
    (cut9_10_z_up r 4 9)
    (cut9_3_z_10p r 4)
    (cut10_2_z_up r 9 3)
    (cut10_4_z_up r 9 2)
    (cut10_9_z_up r 9 4)
    (cut10_3_z_up r 9 10)
    (cut3_2_10_us r 3 h10)
    (cut3_4_10_us r 2 h8)
    (cut3_9_10_us r 4 h6)
    (cut3_10_z_9s r 10 h9)

theorem seed26779 (r : Model) : Yes (asgn r) (seeds 26779) :=
  moveClause r 26779 (sparseMask 0x2f903a7041f05b1072f075b09a909b509c70a7d0af90b75311b311f314d329b329d32a332a536853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 10 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h13)
    (cut2_10_6_us r 4 h11)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h18)
    (cut4_2_z_6s r 2 h12)
    (cut4_10_z_us r 2 4 h15)
    (cut4_3_z_10s r 2 h9)
    (cut4_6_z_us r 2 3 h17)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut3_2_10_6s r h5)
    (cut3_4_10_us r 2 h10)
    (cut3_10_z_us r 10 4 h16)
    (cut3_6_10_us r 3 h8)
    (cut6_2_z_us r 3 6 h20)
    (cut6_4_z_us r 3 2 h19)
    (cut6_10_z_us r 3 4 h14)
    (cut6_3_z_10s r 3 h7)

theorem seed26780 (r : Model) : Yes (asgn r) (seeds 26780) :=
  moveClause r 26780 (sparseMask 0x2ff03bd041f05c707f3081b09a909b509cd0a7d0b030b75315b315f318b329b329d32a732a9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 4 10 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_10_7_us r 4 h11)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut4_2_z_7s r 2 h12)
    (cut4_10_z_us r 2 4 h15)
    (cut4_3_z_10s r 2 h9)
    (cut4_7_z_us r 2 3 h17)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut3_2_10_7s r h5)
    (cut3_4_10_us r 2 h10)
    (cut3_10_z_us r 10 4 h16)
    (cut3_7_10_us r 3 h8)
    (cut7_2_z_us r 3 7 h20)
    (cut7_4_z_us r 3 2 h19)
    (cut7_10_z_us r 3 4 h14)
    (cut7_3_z_10s r 3 h7)

theorem seed26781 (r : Model) : Yes (asgn r) (seeds 26781) :=
  moveClause r 26781 (sparseMask 0x30503d1041f04d605db08a108c509a909b509d00a7d0b0b0b753199319d31c5329b329d32ab38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h12)
    (cut2_10_8_us r 4 h10)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut4_2_z_8s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut4_3_z_10s r 2 h8)
    (cut4_8_z_us r 2 3 h15)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut3_2_10_8s r h5)
    (cut3_4_10_us r 2 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut3_8_10_us r 3 h7)
    (cut8_2_z_us r 3 8 h18)
    (cut8_4_z_us r 3 2 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed26782 (r : Model) : Yes (asgn r) (seeds 26782) :=
  moveClause r 26782 (sparseMask 0x30b03e2041f05ec092f094b09a909b50a7d0b110b7531d131d531f9329b329d32ad38b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h12)
    (cut2_10_9_us r 4 h10)
    (cut2_3_9_10s r h6)
    (cut2_9_z_us r 9 3 h16)
    (cut4_2_z_9s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut4_3_z_10s r 2 h8)
    (cut4_9_z_us r 2 3 h15)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut3_2_10_9s r h5)
    (cut3_4_10_us r 2 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut3_9_10_us r 3 h7)
    (cut9_2_z_up r 3 9 h17)
    (cut9_4_z_up r 3 2 h18)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)

theorem seed26783 (r : Model) : Yes (asgn r) (seeds 26783) :=
  moveClause r 26783 (sparseMask 0x2f903a705b1062106e709b509bf09c70a7d0b7530e5311b311f314d32af32f332f5338b338d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6587 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 4 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_6_us r 2 h14)
    (cut2_10_6_us r 4 h12)
    (cut2_5_6_10s r h6)
    (cut2_6_z_5s r 6 h15)
    (cut4_2_z_6s r 2 h13)
    (cut4_10_z_us r 2 4 h18)
    (cut4_5_z_10s r 2 h10)
    (cut4_6_z_5s r 2 h11)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut5_2_10_6s r h5)
    (cut5_4_10_us r 2 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_6_10_us r 5 h8)
    (cut6_2_z_us r 5 6 h20)
    (cut6_4_z_us r 5 2 h19)
    (cut6_10_z_us r 5 4 h16)
    (cut6_5_z_10s r 5 h7)

theorem seed26784 (r : Model) : Yes (asgn r) (seeds 26784) :=
  moveClause r 26784 (sparseMask 0x2ff03bd05c7062107b109b509bf09cd0a7d0b7530ef315b315f318b32b132f332f53391339337873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6619 r) rfl
  let h14 := neg h (eq6617 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 4 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_7_us r 2 h14)
    (cut2_10_7_us r 4 h12)
    (cut2_5_7_10s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut4_2_z_7s r 2 h13)
    (cut4_10_z_us r 2 4 h18)
    (cut4_5_z_10s r 2 h10)
    (cut4_7_z_5s r 2 h11)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut5_2_10_7s r h5)
    (cut5_4_10_us r 2 h9)
    (cut5_10_z_us r 10 4 h17)
    (cut5_7_10_us r 5 h8)
    (cut7_2_z_us r 5 7 h20)
    (cut7_4_z_us r 5 2 h19)
    (cut7_10_z_us r 5 4 h16)
    (cut7_5_z_10s r 5 h7)

theorem seed26785 (r : Model) : Yes (asgn r) (seeds 26785) :=
  moveClause r 26785 (sparseMask 0x30503d105db062106be086509b509bf09d00a7d0b7530f93199319d31c532b332f332f53397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_10_8_us r 4 h11)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut4_2_z_8s r 2 h12)
    (cut4_10_z_us r 2 4 h16)
    (cut4_5_z_10s r 2 h9)
    (cut4_8_z_5s r 2 h10)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut10_8_z_up r 4 5)
    (cut5_2_10_8s r h5)
    (cut5_4_10_us r 2 h8)
    (cut5_10_z_us r 10 4 h15)
    (cut5_8_10_us r 5 h7)
    (cut8_2_z_us r 5 8 h18)
    (cut8_4_z_us r 5 2 h17)
    (cut8_10_z_up r 5 4 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed26786 (r : Model) : Yes (asgn r) (seeds 26786) :=
  moveClause r 26786 (sparseMask 0x30b03e205ec062108fd09b509bf0a7d0b75310331d131d531f932b532f332f5339b38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6822 r) rfl
  let h9 := neg h (eq6821 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h13)
    (cut2_10_9_us r 4 h11)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut4_2_z_9s r 2 h12)
    (cut4_10_z_us r 2 4 h16)
    (cut4_5_z_10s r 2 h9)
    (cut4_9_z_5s r 2 h10)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_2_10_9s r h5)
    (cut5_4_10_us r 2 h8)
    (cut5_10_z_us r 10 4 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_2_z_up r 5 9 h17)
    (cut9_4_z_up r 5 2 h18)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed26787 (r : Model) : Yes (asgn r) (seeds 26787) :=
  moveClause r 26787 (sparseMask 0x30503d105db06ff078e086909b509c709d00a7d0b7531393199319d31c532bf32f732f9340d384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h13)
    (cut2_10_8_us r 4 h11)
    (cut2_6_8_10s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut4_2_z_8s r 2 h12)
    (cut4_10_z_us r 2 4 h16)
    (cut4_6_z_10s r 2 h9)
    (cut4_8_z_6s r 2 h10)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut10_8_z_up r 4 6)
    (cut6_2_10_8s r h5)
    (cut6_4_10_us r 2 h8)
    (cut6_10_z_us r 10 4 h15)
    (cut6_8_10_us r 6 h7)
    (cut8_2_z_us r 6 8 h18)
    (cut8_4_z_us r 6 2 h17)
    (cut8_10_z_up r 6 4 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed26788 (r : Model) : Yes (asgn r) (seeds 26788) :=
  moveClause r 26788 (sparseMask 0x30b03e205ec06ff090109b509c70a7d0b75314331d131d531f932c132f732f9341138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1244 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 4 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h13)
    (cut2_10_9_us r 4 h11)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut4_2_z_9s r 2 h12)
    (cut4_10_z_us r 2 4 h16)
    (cut4_6_z_10s r 2 h9)
    (cut4_9_z_6s r 2 h10)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut6_2_10_9s r h5)
    (cut6_4_10_us r 2 h8)
    (cut6_10_z_us r 10 4 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_2_z_up r 6 9 h17)
    (cut9_4_z_up r 6 2 h18)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)

theorem seed26789 (r : Model) : Yes (asgn r) (seeds 26789) :=
  moveClause r 26789 (sparseMask 0x30b03b803e205ec07c70905096609b509cd0a7d0b75318131d131d531f932cf32fb32fd38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 4 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h11)
    (cut2_10_9_us r 4 h9)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut4_2_z_9s r 2 h10)
    (cut4_10_z_us r 2 4 h14)
    (cut4_7_z_10s r 2 h7)
    (cut4_9_z_7s r 2 h8)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_2_10_9p r h15)
    (cut7_4_10_us r 2 h6)
    (cut7_10_z_us r 10 4 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_2_z_up r 7 9 h16)
    (cut9_4_z_up r 7 2 h17)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed26790 (r : Model) : Yes (asgn r) (seeds 26790) :=
  moveClause r 26790 (sparseMask 0x37503ce041304d6056305d80879099d09b509d00a7d0ad10b75319131953225326b326d327d32ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h15)
    (cut2_10_z_us r 3 4 h14)
    (cut2_8_z_10s r 3 h10)
    (cut2_3_z_8s r 3 h12)
    (cut4_2_z_us r 2 3 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_8_z_10s r 2 h5)
    (cut4_3_z_8s r 2 h8)
    (cut10_2_z_up r 4 3)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut10_3_z_up r 4 8)
    (cut8_2_10_up r 3 h17)
    (cut8_4_10_up r 2 h19)
    (cut8_10_z_up r 10 4 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_2_8_us r 3 h11)
    (cut3_4_8_us r 2 h9)
    (cut3_10_8_us r 4 h7)
    (cut3_8_z_10s r 8 h6)

theorem seed26791 (r : Model) : Yes (asgn r) (seeds 26791) :=
  moveClause r 26791 (sparseMask 0x30b03e205d805ec0879090909b509d00a7d0b7531bd31d131d531f932df32ff38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h10)
    (cut2_10_9_us r 4 h8)
    (cut2_8_9_10s r h5)
    (cut2_9_z_8s r 9 h11)
    (cut4_2_z_9s r 2 h9)
    (cut4_10_z_us r 2 4 h12)
    (cut4_8_z_10s r 2 h6)
    (cut4_9_z_8s r 2 h7)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_2_10_9p r )
    (cut8_4_10_up r 2 h14)
    (cut8_10_z_up r 10 4 h16)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h13)
    (cut9_4_z_up r 8 2 h15)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed26792 (r : Model) : Yes (asgn r) (seeds 26792) :=
  moveClause r 26792 (sparseMask 0x37504190563090f099d09b50a7d0ad10b7531c931cd322932833285329532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTest r.q 2 4 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_z_us r 3 2 h15)
    (cut2_10_z_us r 3 4 h14)
    (cut2_9_z_10s r 3 h10)
    (cut2_3_z_9s r 3 h12)
    (cut4_2_z_us r 2 3 h16)
    (cut4_10_z_us r 2 4 h13)
    (cut4_9_z_10s r 2 h5)
    (cut4_3_z_9s r 2 h8)
    (cut10_2_z_up r 4 3)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut10_3_z_up r 4 9)
    (cut9_2_10_up r 3)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut9_3_10_up r 9)
    (cut3_2_9_us r 3 h11)
    (cut3_4_9_us r 2 h9)
    (cut3_10_9_us r 4 h7)
    (cut3_9_z_10s r 9 h6)

theorem seed26793 (r : Model) : Yes (asgn r) (seeds 26793) :=
  moveClause r 26793 (sparseMask 0x2f906f9090f09b50a7d0b75311b311f314d31e131e532e732e93301340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1244 r) rfl
  fiveTest r.q 2 4 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_6_us r 2 h15)
    (cut2_10_6_us r 4 h13)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h12)
    (cut4_2_z_6s r 2 h14)
    (cut4_10_z_us r 2 4 h16)
    (cut4_9_z_10s r 2 h8)
    (cut4_6_z_9s r 2 h10)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut9_2_10_up r 6)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut6_2_9_us r 6 h11)
    (cut6_4_9_us r 2 h9)
    (cut6_10_9_us r 4 h7)
    (cut6_9_z_10s r 9 h6)

theorem seed26794 (r : Model) : Yes (asgn r) (seeds 26794) :=
  moveClause r 26794 (sparseMask 0x2ff07c1090f096609b509ca0a7d0b75315b315f318b31e931ed32eb32ed33013791) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1244 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 2 4 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_10_7_us r 4 h11)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_10_z_us r 2 4 h14)
    (cut4_9_z_10s r 2 h6)
    (cut4_7_z_9s r 2 h8)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_2_10_up r 7)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_2_9_us r 7 h9)
    (cut7_4_9_us r 2 h7)
    (cut7_10_9_up r 4 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed26795 (r : Model) : Yes (asgn r) (seeds 26795) :=
  moveClause r 26795 (sparseMask 0x8f00c50145016d03a7049704af0625066d069b0703072f076f09e90a8b0bc730733079307d308331233127323335433545) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7118 r) rfl
  let h6 := neg h (eq7117 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6509 r) rfl
  let h11 := neg h (eq6506 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 3 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h9)
    (cut2_3_6_5s r h6)
    (cut2_0_6_us r 3 h10)
    (cut2_6_z_us r 6 0 h15)
    (cut5_2_z_6s r 2 h8)
    (cut5_3_z_us r 2 5 h21)
    (cut5_0_z_us r 2 3 h24)
    (cut5_6_z_us r 2 0 h14)
    (cut3_2_5_6s r h5)
    (cut3_5_z_us r 5 2 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_6_5_us r 0 h7)
    (cut0_2_z_6s r 3 h11)
    (cut0_5_z_us r 3 2 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_6_z_us r 3 0 h16)
    (cut6_2_z_us r 0 6 h22)
    (cut6_5_z_us r 0 2 h17)
    (cut6_3_z_us r 0 5 h20)
    (cut6_0_z_us r 0 3 h23)

theorem seed26796 (r : Model) : Yes (asgn r) (seeds 26796) :=
  moveClause r 26796 (sparseMask 0x9300c50145018f03bd049704c50625066d06af07cb07f3082d09e90a8b0c0b307330793089308f31633167323535533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6512 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h9)
    (cut2_3_7_5s r h6)
    (cut2_0_7_us r 3 h10)
    (cut2_7_z_us r 7 0 h15)
    (cut5_2_z_7s r 2 h8)
    (cut5_3_z_us r 2 5 h21)
    (cut5_0_z_us r 2 3 h24)
    (cut5_7_z_us r 2 0 h14)
    (cut3_2_5_7s r h5)
    (cut3_5_z_us r 5 2 h18)
    (cut3_0_5_us r 3 h12)
    (cut3_7_5_us r 0 h7)
    (cut0_2_z_7s r 3 h11)
    (cut0_5_z_us r 3 2 h19)
    (cut0_3_z_5s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_2_z_us r 0 7 h22)
    (cut7_5_z_us r 0 2 h17)
    (cut7_3_z_us r 0 5 h20)
    (cut7_0_z_us r 0 3 h23)

theorem seed26797 (r : Model) : Yes (asgn r) (seeds 26797) :=
  moveClause r 26797 (sparseMask 0x8f00c50281029903a7049704af063d066d069b0719072f076f0a2b0a8b0ac330cf30d3312331273233323d323f35433545) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7118 r) rfl
  let h6 := neg h (eq7117 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 3 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h11)
    (cut2_3_6_5s r h6)
    (cut2_1_6_us r 3 h7)
    (cut2_6_z_us r 6 1 h15)
    (cut5_2_z_6s r 2 h10)
    (cut5_3_z_us r 2 5 h21)
    (cut5_1_z_us r 2 3 h24)
    (cut5_6_z_us r 2 1 h14)
    (cut3_2_5_6s r h5)
    (cut3_5_z_us r 5 2 h18)
    (cut3_1_5_us r 3 h12)
    (cut3_6_5_us r 1 h9)
    (cut1_2_z_6s r 3 h8)
    (cut1_5_z_us r 3 2 h19)
    (cut1_3_z_5s r 3 h13)
    (cut1_6_z_us r 3 1 h16)
    (cut6_2_z_us r 1 6 h22)
    (cut6_5_z_us r 1 2 h17)
    (cut6_3_z_us r 1 5 h20)
    (cut6_1_z_us r 1 3 h23)

theorem seed26798 (r : Model) : Yes (asgn r) (seeds 26798) :=
  moveClause r 26798 (sparseMask 0x9300c5028102af03bd049704c5063d066d06af07df07f3082d0a370a8b0ac330cf30d33163316732353251325335533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7126 r) rfl
  let h6 := neg h (eq7125 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 3 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h11)
    (cut2_3_7_5s r h6)
    (cut2_1_7_us r 3 h7)
    (cut2_7_z_us r 7 1 h15)
    (cut5_2_z_7s r 2 h10)
    (cut5_3_z_us r 2 5 h21)
    (cut5_1_z_us r 2 3 h24)
    (cut5_7_z_us r 2 1 h14)
    (cut3_2_5_7s r h5)
    (cut3_5_z_us r 5 2 h18)
    (cut3_1_5_us r 3 h12)
    (cut3_7_5_us r 1 h9)
    (cut1_2_z_7s r 3 h8)
    (cut1_5_z_us r 3 2 h19)
    (cut1_3_z_5s r 3 h13)
    (cut1_7_z_us r 3 1 h16)
    (cut7_2_z_us r 1 7 h22)
    (cut7_5_z_us r 1 2 h17)
    (cut7_3_z_us r 1 5 h20)
    (cut7_1_z_us r 1 3 h23)

theorem seed26799 (r : Model) : Yes (asgn r) (seeds 26799) :=
  moveClause r 26799 (sparseMask 0x9f00c502810497063d066d0991099d09bf0a4d0a8b0ac330cf30d3320d3211323b3297329935833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h11)
    (cut2_3_10_5s r h6)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h15)
    (cut5_2_z_10s r 2 h10)
    (cut5_3_z_us r 2 5 h19)
    (cut5_1_z_us r 2 3 h20)
    (cut5_10_z_us r 2 1 h14)
    (cut3_2_5_10s r h5)
    (cut3_5_z_us r 5 2 h17)
    (cut3_1_5_us r 3 h12)
    (cut3_10_5_us r 1 h9)
    (cut1_2_z_10s r 3 h8)
    (cut1_5_z_us r 3 2 h18)
    (cut1_3_z_5s r 3 h13)
    (cut1_10_z_us r 3 1 h16)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed26800 (r : Model) : Yes (asgn r) (seeds 26800) :=
  moveClause r 26800 (sparseMask 0x3110401049704af066d069b076f097509c70a8b0af9314d320d3211321532193233334d35833585359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq7150 r) rfl
  let h7 := neg h (eq7149 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 5 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_3_10_5s r h7)
    (cut2_6_10_us r 3 h11)
    (cut2_10_z_6s r 10 h14)
    (cut5_2_z_10s r 2 h12)
    (cut5_3_z_us r 2 5 h20)
    (cut5_6_z_us r 2 3 h16)
    (cut5_10_z_6s r 2 h8)
    (cut3_2_5_10s r h6)
    (cut3_5_z_us r 5 2 h18)
    (cut3_6_5_us r 3 h9)
    (cut3_10_5_6s r h5)
    (cut6_2_z_10s r 3 h10)
    (cut6_5_z_us r 3 2 h17)
    (cut6_3_z_us r 3 5 h19)
    (cut6_10_z_us r 3 6 h15)
    (cut10_2_z_up r 6 10)
    (cut10_5_z_up r 6 2)
    (cut10_3_z_up r 6 5)
    (cut10_6_z_up r 6 3)

theorem seed26801 (r : Model) : Yes (asgn r) (seeds 26801) :=
  moveClause r 26801 (sparseMask 0x3110401049704c5066d06af082d097909cd0a8b0b03318b320d3211321d32213235335f3583358535a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq7150 r) rfl
  let h7 := neg h (eq7149 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 5 3 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_3_10_5s r h7)
    (cut2_7_10_us r 3 h11)
    (cut2_10_z_7s r 10 h14)
    (cut5_2_z_10s r 2 h12)
    (cut5_3_z_us r 2 5 h20)
    (cut5_7_z_us r 2 3 h16)
    (cut5_10_z_7s r 2 h8)
    (cut3_2_5_10s r h6)
    (cut3_5_z_us r 5 2 h18)
    (cut3_7_5_us r 3 h9)
    (cut3_10_5_7s r h5)
    (cut7_2_z_10s r 3 h10)
    (cut7_5_z_us r 3 2 h17)
    (cut7_3_z_us r 3 5 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_2_z_up r 7 10)
    (cut10_5_z_up r 7 2)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)

theorem seed26802 (r : Model) : Yes (asgn r) (seeds 26802) :=
  moveClause r 26802 (sparseMask 0x8f00c503d1049704d9066d06c106f3079108d508e30a8b0b0b31233127313931a931ad32373275336333653543354535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7171 r) rfl
  let h6 := neg h (eq7118 r) rfl
  let h7 := neg h (eq7117 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 3 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h16)
    (cut2_3_6_5s r h7)
    (cut2_8_6_us r 3 h14)
    (cut2_6_z_8s r 6 h13)
    (cut5_2_z_6s r 2 h15)
    (cut5_3_z_us r 2 5 h23)
    (cut5_8_z_us r 2 3 h18)
    (cut5_6_z_8s r 2 h9)
    (cut3_2_5_6s r h6)
    (cut3_5_z_us r 5 2 h21)
    (cut3_8_5_us r 3 h11)
    (cut3_6_5_8s r h5)
    (cut8_2_z_us r 3 6 h24)
    (cut8_5_z_us r 3 2 h20)
    (cut8_3_z_us r 3 5 h22)
    (cut8_6_z_us r 3 8 h19)
    (cut6_2_8_us r 6 h12)
    (cut6_5_8_us r 2 h8)
    (cut6_3_8_us r 5 h10)
    (cut6_8_z_us r 8 3 h17)

theorem seed26803 (r : Model) : Yes (asgn r) (seeds 26803) :=
  moveClause r 26803 (sparseMask 0x9300c503d1049704d9066d06c107bb084b08d508ef0a8b0b0b31633167317731b131b5323732793369336b3553355535b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq7126 r) rfl
  let h7 := neg h (eq7125 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 3 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_3_7_5s r h7)
    (cut2_8_7_us r 3 h14)
    (cut2_7_z_8s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_3_z_us r 2 5 h23)
    (cut5_8_z_us r 2 3 h18)
    (cut5_7_z_8s r 2 h9)
    (cut3_2_5_7s r h6)
    (cut3_5_z_us r 5 2 h21)
    (cut3_8_5_us r 3 h11)
    (cut3_7_5_8s r h5)
    (cut8_2_z_us r 3 7 h24)
    (cut8_5_z_us r 3 2 h20)
    (cut8_3_z_us r 3 5 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut7_2_8_us r 7 h12)
    (cut7_5_8_us r 2 h8)
    (cut7_3_8_us r 5 h10)
    (cut7_8_z_us r 8 3 h17)

theorem seed26804 (r : Model) : Yes (asgn r) (seeds 26804) :=
  moveClause r 26804 (sparseMask 0x30b03d003e20401049704d904ea066d06c106d008d508f60909096e0a8b0b0b31bd31d931dd31f13237336f3573357535b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq7142 r) rfl
  let h7 := neg h (eq7141 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 3 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h12)
    (cut2_3_9_5s r h7)
    (cut2_8_9_us r 3 h10)
    (cut2_9_z_8s r 9 h13)
    (cut5_2_z_9s r 2 h11)
    (cut5_3_z_us r 2 5 h18)
    (cut5_8_z_us r 2 3 h14)
    (cut5_9_z_8s r 2 h8)
    (cut3_2_5_9s r h6)
    (cut3_5_z_us r 5 2 h16)
    (cut3_8_5_us r 3 h9)
    (cut3_9_5_8s r h5)
    (cut8_2_z_9p r 3 h19)
    (cut8_5_z_us r 3 2 h15)
    (cut8_3_z_us r 3 5 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_5_z_up r 8 2 h22)
    (cut9_3_z_up r 8 5 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed26805 (r : Model) : Yes (asgn r) (seeds 26805) :=
  moveClause r 26805 (sparseMask 0x31103ce0401049704d9066d06c108d5097d09d00a8b0b0b31c5320d32113225323733733583358535b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq7150 r) rfl
  let h7 := neg h (eq7149 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_3_10_5s r h7)
    (cut2_8_10_us r 3 h10)
    (cut2_10_z_8s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_3_z_us r 2 5 h18)
    (cut5_8_z_us r 2 3 h14)
    (cut5_10_z_8s r 2 h8)
    (cut3_2_5_10s r h6)
    (cut3_5_z_us r 5 2 h16)
    (cut3_8_5_us r 3 h9)
    (cut3_10_5_8s r h5)
    (cut8_2_z_10p r 3 h19)
    (cut8_5_z_us r 3 2 h15)
    (cut8_3_z_us r 3 5 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_5_z_up r 8 2)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)

theorem seed26806 (r : Model) : Yes (asgn r) (seeds 26806) :=
  moveClause r 26806 (sparseMask 0x9300c503e2049704ea066d06d007c10856095709690a8b0b1131633167318131e931ed32393291337d337f3553355535bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7178 r) rfl
  let h6 := neg h (eq7126 r) rfl
  let h7 := neg h (eq7125 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 5 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_3_7_5s r h7)
    (cut2_9_7_us r 3 h14)
    (cut2_7_z_9s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_3_z_us r 2 5 h20)
    (cut5_9_z_us r 2 3 h18)
    (cut5_7_z_9s r 2 h9)
    (cut3_2_5_7s r h6)
    (cut3_5_z_us r 5 2 h19)
    (cut3_9_5_us r 3 h11)
    (cut3_7_5_9s r h5)
    (cut9_2_z_up r 3 7 h21)
    (cut9_5_z_up r 3 2 h23)
    (cut9_3_z_up r 3 5 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_2_9_us r 7 h12)
    (cut7_5_9_us r 2 h8)
    (cut7_3_9_us r 5 h10)
    (cut7_9_z_us r 9 3 h17)

theorem seed26807 (r : Model) : Yes (asgn r) (seeds 26807) :=
  moveClause r 26807 (sparseMask 0x3110401049704ea066d06d0095709810a8b0b1131f9320d32113229323933873583358535c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq7150 r) rfl
  let h7 := neg h (eq7149 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 3 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_3_10_5s r h7)
    (cut2_9_10_us r 3 h10)
    (cut2_10_z_9s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_3_z_us r 2 5 h16)
    (cut5_9_z_us r 2 3 h14)
    (cut5_10_z_9s r 2 h8)
    (cut3_2_5_10s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut3_9_5_us r 3 h9)
    (cut3_10_5_9s r h5)
    (cut9_2_z_10p r 3)
    (cut9_5_z_up r 3 2 h18)
    (cut9_3_z_up r 3 5 h17)
    (cut9_10_z_up r 3 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)

theorem seed26808 (r : Model) : Yes (asgn r) (seeds 26808) :=
  moveClause r 26808 (sparseMask 0x8f00c50497066d06ff09bf09c70a8b0b1531233127314d32153219323b32a5338b338d3543354535c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq7118 r) rfl
  let h7 := neg h (eq7117 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 2 5 3 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h16)
    (cut2_3_6_5s r h7)
    (cut2_10_6_us r 3 h14)
    (cut2_6_z_10s r 6 h13)
    (cut5_2_z_6s r 2 h15)
    (cut5_3_z_us r 2 5 h20)
    (cut5_10_z_us r 2 3 h18)
    (cut5_6_z_10s r 2 h9)
    (cut3_2_5_6s r h6)
    (cut3_5_z_us r 5 2 h19)
    (cut3_10_5_us r 3 h11)
    (cut3_6_5_10s r h5)
    (cut10_2_z_up r 3 6)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)
    (cut10_6_z_up r 3 10)
    (cut6_2_10_us r 6 h12)
    (cut6_5_10_us r 2 h8)
    (cut6_3_10_us r 5 h10)
    (cut6_10_z_us r 10 3 h17)

theorem seed26809 (r : Model) : Yes (asgn r) (seeds 26809) :=
  moveClause r 26809 (sparseMask 0x9300c50497066d07c709bf09cd0a8b0b1531633167318b321d3221323b32a9339133933553355535c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq7126 r) rfl
  let h7 := neg h (eq7125 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 2 5 3 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_3_7_5s r h7)
    (cut2_10_7_us r 3 h14)
    (cut2_7_z_10s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_3_z_us r 2 5 h20)
    (cut5_10_z_us r 2 3 h18)
    (cut5_7_z_10s r 2 h9)
    (cut3_2_5_7s r h6)
    (cut3_5_z_us r 5 2 h19)
    (cut3_10_5_us r 3 h11)
    (cut3_7_5_10s r h5)
    (cut10_2_z_up r 3 7)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h12)
    (cut7_5_10_us r 2 h8)
    (cut7_3_10_us r 5 h10)
    (cut7_10_z_us r 10 3 h17)

theorem seed26810 (r : Model) : Yes (asgn r) (seeds 26810) :=
  moveClause r 26810 (sparseMask 0x30503ce0401049704d6066d06be087909bf09d00a8b0b1531a131a531c53225323b33973563356535cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq7134 r) rfl
  let h7 := neg h (eq7133 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 3 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_3_8_5s r h7)
    (cut2_10_8_us r 3 h11)
    (cut2_8_z_10s r 8 h10)
    (cut5_2_z_8s r 2 h12)
    (cut5_3_z_us r 2 5 h16)
    (cut5_10_z_us r 2 3 h14)
    (cut5_8_z_10s r 2 h8)
    (cut3_2_5_8s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_8_5_10s r h5)
    (cut10_2_z_up r 3 8)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h17)
    (cut8_5_10_up r 2 h19)
    (cut8_3_10_up r 5 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed26811 (r : Model) : Yes (asgn r) (seeds 26811) :=
  moveClause r 26811 (sparseMask 0x30b04010497066d090f09bf0a8b0b1531d931dd31f93229323b339b3573357535cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq7142 r) rfl
  let h7 := neg h (eq7141 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTest r.q 2 5 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_3_9_5s r h7)
    (cut2_10_9_us r 3 h11)
    (cut2_9_z_10s r 9 h10)
    (cut5_2_z_9s r 2 h12)
    (cut5_3_z_us r 2 5 h16)
    (cut5_10_z_us r 2 3 h14)
    (cut5_9_z_10s r 2 h8)
    (cut3_2_5_9s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut3_10_5_us r 3 h9)
    (cut3_9_5_10s r h5)
    (cut10_2_z_up r 3 9)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)

theorem seed26812 (r : Model) : Yes (asgn r) (seeds 26812) :=
  moveClause r 26812 (sparseMask 0x8f00ff0145016d03a7059905b106250685069b0703072f076f09fd0a8b0bc7307d308330b730b93123312732af35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h9)
    (cut2_4_6_5s r h6)
    (cut2_0_6_us r 4 h12)
    (cut2_6_z_us r 6 0 h15)
    (cut5_2_z_6s r 2 h8)
    (cut5_4_z_us r 2 5 h21)
    (cut5_0_z_us r 2 4 h24)
    (cut5_6_z_us r 2 0 h14)
    (cut4_2_5_6s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_6_5_us r 0 h7)
    (cut0_2_z_6s r 4 h13)
    (cut0_5_z_us r 4 2 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_6_z_us r 4 0 h16)
    (cut6_2_z_us r 0 6 h22)
    (cut6_5_z_us r 0 2 h17)
    (cut6_4_z_us r 0 5 h20)
    (cut6_0_z_us r 0 4 h23)

theorem seed26813 (r : Model) : Yes (asgn r) (seeds 26813) :=
  moveClause r 26813 (sparseMask 0x9300ff0145018f03bd059905c70625068506af07cb07f3082d09fd0a8b0c0b3089308f30b730b93163316732b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h9)
    (cut2_4_7_5s r h6)
    (cut2_0_7_us r 4 h12)
    (cut2_7_z_us r 7 0 h15)
    (cut5_2_z_7s r 2 h8)
    (cut5_4_z_us r 2 5 h21)
    (cut5_0_z_us r 2 4 h24)
    (cut5_7_z_us r 2 0 h14)
    (cut4_2_5_7s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_7_5_us r 0 h7)
    (cut0_2_z_7s r 4 h13)
    (cut0_5_z_us r 4 2 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_2_z_us r 0 7 h22)
    (cut7_5_z_us r 0 2 h17)
    (cut7_4_z_us r 0 5 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed26814 (r : Model) : Yes (asgn r) (seeds 26814) :=
  moveClause r 26814 (sparseMask 0x9700ff014501ab03d1059905db0625068506c1087d08a108d509fd0a8b0c4d3095309b30b730b931a131a532b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 4 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h9)
    (cut2_4_8_5s r h6)
    (cut2_0_8_us r 4 h12)
    (cut2_8_z_us r 8 0 h15)
    (cut5_2_z_8s r 2 h8)
    (cut5_4_z_us r 2 5 h21)
    (cut5_0_z_us r 2 4 h24)
    (cut5_8_z_us r 2 0 h14)
    (cut4_2_5_8s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_0_5_us r 4 h10)
    (cut4_8_5_us r 0 h7)
    (cut0_2_z_8s r 4 h13)
    (cut0_5_z_us r 4 2 h19)
    (cut0_4_z_5s r 4 h11)
    (cut0_8_z_us r 4 0 h16)
    (cut8_2_z_us r 0 8 h22)
    (cut8_5_z_us r 0 2 h17)
    (cut8_4_z_us r 0 5 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed26815 (r : Model) : Yes (asgn r) (seeds 26815) :=
  moveClause r 26815 (sparseMask 0x9b00ff014501c003e2059905ec0625068506d00913092f095709fd0a8b0c8d30a130a730b730b931d931dd32b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 5 4 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h9)
    (cut2_4_9_5s r h6)
    (cut2_0_9_us r 4 h12)
    (cut2_9_z_us r 9 0 h15)
    (cut5_2_z_9s r 2 h8)
    (cut5_4_z_us r 2 5 h19)
    (cut5_0_z_us r 2 4 h20)
    (cut5_9_z_us r 2 0 h14)
    (cut4_2_5_9s r h5)
    (cut4_5_z_us r 5 2 h17)
    (cut4_0_5_us r 4 h10)
    (cut4_9_5_us r 0 h7)
    (cut0_2_z_9s r 4 h13)
    (cut0_5_z_us r 4 2 h18)
    (cut0_4_z_5s r 4 h11)
    (cut0_9_z_us r 4 0 h16)
    (cut9_2_z_up r 0 9 h22)
    (cut9_5_z_up r 0 2 h24)
    (cut9_4_z_up r 0 5 h23)
    (cut9_0_z_up r 0 4 h21)

theorem seed26816 (r : Model) : Yes (asgn r) (seeds 26816) :=
  moveClause r 26816 (sparseMask 0x9f00ff01450599062506850985099d09bf09fd0a8b0ccb30ad30b330b730b9320d321132b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 5 4 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h9)
    (cut2_4_10_5s r h6)
    (cut2_0_10_us r 4 h12)
    (cut2_10_z_us r 10 0 h15)
    (cut5_2_z_10s r 2 h8)
    (cut5_4_z_us r 2 5 h19)
    (cut5_0_z_us r 2 4 h20)
    (cut5_10_z_us r 2 0 h14)
    (cut4_2_5_10s r h5)
    (cut4_5_z_us r 5 2 h17)
    (cut4_0_5_us r 4 h10)
    (cut4_10_5_us r 0 h7)
    (cut0_2_z_10s r 4 h13)
    (cut0_5_z_us r 4 2 h18)
    (cut0_4_z_5s r 4 h11)
    (cut0_10_z_us r 4 0 h16)
    (cut10_2_z_up r 0 10)
    (cut10_5_z_up r 0 2)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)

theorem seed26817 (r : Model) : Yes (asgn r) (seeds 26817) :=
  moveClause r 26817 (sparseMask 0x8f00ff0281029903a7059905b1063d0685069b0719072f076f0a2b0a8b0b2530d730db31233127323d323f32af35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7120 r) rfl
  let h6 := neg h (eq7119 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 4 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h11)
    (cut2_4_6_5s r h6)
    (cut2_1_6_us r 4 h8)
    (cut2_6_z_us r 6 1 h15)
    (cut5_2_z_6s r 2 h10)
    (cut5_4_z_us r 2 5 h21)
    (cut5_1_z_us r 2 4 h24)
    (cut5_6_z_us r 2 1 h14)
    (cut4_2_5_6s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_1_5_us r 4 h12)
    (cut4_6_5_us r 1 h7)
    (cut1_2_z_6s r 4 h9)
    (cut1_5_z_us r 4 2 h19)
    (cut1_4_z_5s r 4 h13)
    (cut1_6_z_us r 4 1 h16)
    (cut6_2_z_us r 1 6 h22)
    (cut6_5_z_us r 1 2 h17)
    (cut6_4_z_us r 1 5 h20)
    (cut6_1_z_us r 1 4 h23)

theorem seed26818 (r : Model) : Yes (asgn r) (seeds 26818) :=
  moveClause r 26818 (sparseMask 0x9300ff028102af03bd059905c7063d068506af07df07f3082d0a370a8b0b2530d730db316331673251325332b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 4 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h11)
    (cut2_4_7_5s r h6)
    (cut2_1_7_us r 4 h8)
    (cut2_7_z_us r 7 1 h15)
    (cut5_2_z_7s r 2 h10)
    (cut5_4_z_us r 2 5 h21)
    (cut5_1_z_us r 2 4 h24)
    (cut5_7_z_us r 2 1 h14)
    (cut4_2_5_7s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_1_5_us r 4 h12)
    (cut4_7_5_us r 1 h7)
    (cut1_2_z_7s r 4 h9)
    (cut1_5_z_us r 4 2 h19)
    (cut1_4_z_5s r 4 h13)
    (cut1_7_z_us r 4 1 h16)
    (cut7_2_z_us r 1 7 h22)
    (cut7_5_z_us r 1 2 h17)
    (cut7_4_z_us r 1 5 h20)
    (cut7_1_z_us r 1 4 h23)

theorem seed26819 (r : Model) : Yes (asgn r) (seeds 26819) :=
  moveClause r 26819 (sparseMask 0x9f00ff02810599063d06850991099d09bf0a4d0a8b0b2530d730db320d32113297329932b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 2 5 4 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h11)
    (cut2_4_10_5s r h6)
    (cut2_1_10_us r 4 h8)
    (cut2_10_z_us r 10 1 h15)
    (cut5_2_z_10s r 2 h10)
    (cut5_4_z_us r 2 5 h19)
    (cut5_1_z_us r 2 4 h20)
    (cut5_10_z_us r 2 1 h14)
    (cut4_2_5_10s r h5)
    (cut4_5_z_us r 5 2 h17)
    (cut4_1_5_us r 4 h12)
    (cut4_10_5_us r 1 h7)
    (cut1_2_z_10s r 4 h9)
    (cut1_5_z_us r 4 2 h18)
    (cut1_4_z_5s r 4 h13)
    (cut1_10_z_us r 4 1 h16)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed26820 (r : Model) : Yes (asgn r) (seeds 26820) :=
  moveClause r 26820 (sparseMask 0x9300ff03bd049704c5059905c7066d068506af07f30807082d0a8b0b030b413153315731633167322f323132b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 5 4 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h11)
    (cut2_4_7_5s r h6)
    (cut2_3_7_us r 4 h13)
    (cut2_7_z_us r 7 3 h16)
    (cut5_2_z_7s r 2 h10)
    (cut5_4_z_us r 2 5 h21)
    (cut5_3_z_us r 2 4 h23)
    (cut5_7_z_us r 2 3 h14)
    (cut4_2_5_7s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_3_5_us r 4 h8)
    (cut4_7_5_us r 3 h7)
    (cut3_2_z_7s r 4 h12)
    (cut3_5_z_us r 4 2 h19)
    (cut3_4_z_5s r 4 h9)
    (cut3_7_z_us r 4 3 h15)
    (cut7_2_z_us r 3 7 h24)
    (cut7_5_z_us r 3 2 h17)
    (cut7_4_z_us r 3 5 h20)
    (cut7_3_z_us r 3 4 h22)

theorem seed26821 (r : Model) : Yes (asgn r) (seeds 26821) :=
  moveClause r 26821 (sparseMask 0x9700ff03d1049704d9059905db066d068506c108a108b308d50a8b0b0b0b413191319531a131a5322f323132b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 4 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h11)
    (cut2_4_8_5s r h6)
    (cut2_3_8_us r 4 h13)
    (cut2_8_z_us r 8 3 h16)
    (cut5_2_z_8s r 2 h10)
    (cut5_4_z_us r 2 5 h21)
    (cut5_3_z_us r 2 4 h23)
    (cut5_8_z_us r 2 3 h14)
    (cut4_2_5_8s r h5)
    (cut4_5_z_us r 5 2 h18)
    (cut4_3_5_us r 4 h8)
    (cut4_8_5_us r 3 h7)
    (cut3_2_z_8s r 4 h12)
    (cut3_5_z_us r 4 2 h19)
    (cut3_4_z_5s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_2_z_us r 3 8 h24)
    (cut8_5_z_us r 3 2 h17)
    (cut8_4_z_us r 3 5 h20)
    (cut8_3_z_us r 3 4 h22)

theorem seed26822 (r : Model) : Yes (asgn r) (seeds 26822) :=
  moveClause r 26822 (sparseMask 0x9b00ff03e2049704ea059905ec066d068506d0092f093d09570a8b0b110b4131c931cd31d931dd322f323132b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 5 4 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h11)
    (cut2_4_9_5s r h6)
    (cut2_3_9_us r 4 h13)
    (cut2_9_z_us r 9 3 h16)
    (cut5_2_z_9s r 2 h10)
    (cut5_4_z_us r 2 5 h19)
    (cut5_3_z_us r 2 4 h20)
    (cut5_9_z_us r 2 3 h14)
    (cut4_2_5_9s r h5)
    (cut4_5_z_us r 5 2 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_9_5_us r 3 h7)
    (cut3_2_z_9s r 4 h12)
    (cut3_5_z_us r 4 2 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_2_z_up r 3 9 h21)
    (cut9_5_z_up r 3 2 h24)
    (cut9_4_z_up r 3 5 h23)
    (cut9_3_z_up r 3 4 h22)

theorem seed26823 (r : Model) : Yes (asgn r) (seeds 26823) :=
  moveClause r 26823 (sparseMask 0x9f00ff04970599066d0685099d09a909bf0a8b0b150b4131fd3201320d3211322f323132b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 2 5 4 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h11)
    (cut2_4_10_5s r h6)
    (cut2_3_10_us r 4 h13)
    (cut2_10_z_us r 10 3 h16)
    (cut5_2_z_10s r 2 h10)
    (cut5_4_z_us r 2 5 h19)
    (cut5_3_z_us r 2 4 h20)
    (cut5_10_z_us r 2 3 h14)
    (cut4_2_5_10s r h5)
    (cut4_5_z_us r 5 2 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_10_5_us r 3 h7)
    (cut3_2_z_10s r 4 h12)
    (cut3_5_z_us r 4 2 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed26824 (r : Model) : Yes (asgn r) (seeds 26824) :=
  moveClause r 26824 (sparseMask 0x9300ff03bd059905b105c70685069b06af076f078107b5083d0a8b0b59312f31633167316b316f32af33413557355935cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 5 4 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h13)
    (cut2_4_7_5s r h7)
    (cut2_6_7_us r 4 h11)
    (cut2_7_z_6s r 7 h14)
    (cut5_2_z_7s r 2 h12)
    (cut5_4_z_us r 2 5 h23)
    (cut5_6_z_us r 2 4 h17)
    (cut5_7_z_6s r 2 h8)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_7_5_6s r h5)
    (cut6_2_z_7s r 4 h10)
    (cut6_5_z_us r 4 2 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_7_z_us r 4 6 h15)
    (cut7_2_z_us r 6 7 h24)
    (cut7_5_z_us r 6 2 h18)
    (cut7_4_z_us r 6 5 h21)
    (cut7_6_z_us r 6 4 h16)

theorem seed26825 (r : Model) : Yes (asgn r) (seeds 26825) :=
  moveClause r 26825 (sparseMask 0x9700ff03d1059905b105db0685069b06c1076f0791086908e30a8b0b59313931a131a531a931ad32af33453567356935d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 4 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_4_8_5s r h7)
    (cut2_6_8_us r 4 h11)
    (cut2_8_z_6s r 8 h14)
    (cut5_2_z_8s r 2 h12)
    (cut5_4_z_us r 2 5 h23)
    (cut5_6_z_us r 2 4 h17)
    (cut5_8_z_6s r 2 h8)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_8_5_6s r h5)
    (cut6_2_z_8s r 4 h10)
    (cut6_5_z_us r 4 2 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_8_z_us r 4 6 h15)
    (cut8_2_z_us r 6 8 h24)
    (cut8_5_z_us r 6 2 h18)
    (cut8_4_z_us r 6 5 h21)
    (cut8_6_z_us r 6 4 h16)

theorem seed26826 (r : Model) : Yes (asgn r) (seeds 26826) :=
  moveClause r 26826 (sparseMask 0x9700ff03d1059905c705db068506af06c1082d084b086d08ef0a8b0b63317731a131a531b131b532b133573567356935d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 4 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_4_8_5s r h7)
    (cut2_7_8_us r 4 h11)
    (cut2_8_z_7s r 8 h14)
    (cut5_2_z_8s r 2 h12)
    (cut5_4_z_us r 2 5 h23)
    (cut5_7_z_us r 2 4 h17)
    (cut5_8_z_7s r 2 h8)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h20)
    (cut4_7_5_us r 4 h9)
    (cut4_8_5_7s r h5)
    (cut7_2_z_8s r 4 h10)
    (cut7_5_z_us r 4 2 h19)
    (cut7_4_z_us r 4 5 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_2_z_us r 7 8 h24)
    (cut8_5_z_us r 7 2 h18)
    (cut8_4_z_us r 7 5 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed26827 (r : Model) : Yes (asgn r) (seeds 26827) :=
  moveClause r 26827 (sparseMask 0x8f00ff03d1059905db068506c106f3079108d508e30a8b0b6b31233127313931a931ad32b332d9336333653547354935df) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 4 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h16)
    (cut2_4_6_5s r h7)
    (cut2_8_6_us r 4 h14)
    (cut2_6_z_8s r 6 h13)
    (cut5_2_z_6s r 2 h15)
    (cut5_4_z_us r 2 5 h23)
    (cut5_8_z_us r 2 4 h18)
    (cut5_6_z_8s r 2 h9)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_6_5_8s r h5)
    (cut8_2_z_us r 4 6 h24)
    (cut8_5_z_us r 4 2 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_6_z_us r 4 8 h19)
    (cut6_2_8_us r 6 h12)
    (cut6_5_8_us r 2 h8)
    (cut6_4_8_us r 5 h10)
    (cut6_8_z_us r 8 4 h17)

theorem seed26828 (r : Model) : Yes (asgn r) (seeds 26828) :=
  moveClause r 26828 (sparseMask 0x9300ff03d1059905db068506c107bb084b08d508ef0a8b0b6b31633167317731b131b532b332dd3369336b3557355935e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 5 4 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_4_7_5s r h7)
    (cut2_8_7_us r 4 h14)
    (cut2_7_z_8s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_4_z_us r 2 5 h23)
    (cut5_8_z_us r 2 4 h18)
    (cut5_7_z_8s r 2 h9)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut8_2_z_us r 4 7 h24)
    (cut8_5_z_us r 4 2 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut7_2_8_us r 7 h12)
    (cut7_5_8_us r 2 h8)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)

theorem seed26829 (r : Model) : Yes (asgn r) (seeds 26829) :=
  moveClause r 26829 (sparseMask 0x30b03d003e20509059905db05ec068506c106d008d508f60909096e0a8b0b6b31bd31d931dd31f132b3336f3577357935e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7197 r) rfl
  let h6 := neg h (eq7144 r) rfl
  let h7 := neg h (eq7143 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h12)
    (cut2_4_9_5s r h7)
    (cut2_8_9_us r 4 h10)
    (cut2_9_z_8s r 9 h13)
    (cut5_2_z_9s r 2 h11)
    (cut5_4_z_us r 2 5 h18)
    (cut5_8_z_us r 2 4 h14)
    (cut5_9_z_8s r 2 h8)
    (cut4_2_5_9s r h6)
    (cut4_5_z_us r 5 2 h16)
    (cut4_8_5_us r 4 h9)
    (cut4_9_5_8s r h5)
    (cut8_2_z_9p r 4 h19)
    (cut8_5_z_us r 4 2 h15)
    (cut8_4_z_us r 4 5 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_5_z_up r 8 2 h22)
    (cut9_4_z_up r 8 5 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed26830 (r : Model) : Yes (asgn r) (seeds 26830) :=
  moveClause r 26830 (sparseMask 0x9300ff03e2059905ec068506d007c10856095709690a8b0b7131633167318131e931ed32b532ed337d337f3557355935e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 5 4 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_4_7_5s r h7)
    (cut2_9_7_us r 4 h14)
    (cut2_7_z_9s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_4_z_us r 2 5 h20)
    (cut5_9_z_us r 2 4 h18)
    (cut5_7_z_9s r 2 h9)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut4_9_5_us r 4 h11)
    (cut4_7_5_9s r h5)
    (cut9_2_z_up r 4 7 h21)
    (cut9_5_z_up r 4 2 h23)
    (cut9_4_z_up r 4 5 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_2_9_us r 7 h12)
    (cut7_5_9_us r 2 h8)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed26831 (r : Model) : Yes (asgn r) (seeds 26831) :=
  moveClause r 26831 (sparseMask 0x9700ff03d003e2059905da05ec068506c006d0087308f60957096e0a8b0b7131a131a531bd31f132b533833567356935eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 5 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_4_8_5s r h7)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h10)
    (cut5_2_z_8s r 2 h12)
    (cut5_4_z_us r 2 5 h16)
    (cut5_9_z_us r 2 4 h14)
    (cut5_8_z_9s r 2 h8)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut9_2_z_up r 4 8 h18)
    (cut9_5_z_up r 4 2 h22)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_5_9_up r 2 h21)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed26832 (r : Model) : Yes (asgn r) (seeds 26832) :=
  moveClause r 26832 (sparseMask 0x3110509059905ec068506d0095709810a8b0b7131f9320d3211322932b533873587358935ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq7152 r) rfl
  let h7 := neg h (eq7151 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_4_10_5s r h7)
    (cut2_9_10_us r 4 h10)
    (cut2_10_z_9s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_4_z_us r 2 5 h16)
    (cut5_9_z_us r 2 4 h14)
    (cut5_10_z_9s r 2 h8)
    (cut4_2_5_10s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_10_5_9s r h5)
    (cut9_2_z_10p r 4)
    (cut9_5_z_up r 4 2 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed26833 (r : Model) : Yes (asgn r) (seeds 26833) :=
  moveClause r 26833 (sparseMask 0x9f00ff059905ec068506d0095709810a8b0b7131f9320d3211322932b533873587358935ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq7152 r) rfl
  let h7 := neg h (eq7151 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 5 4 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_4_10_5s r h7)
    (cut2_9_10_us r 4 h10)
    (cut2_10_z_9s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_4_z_us r 2 5 h16)
    (cut5_9_z_us r 2 4 h14)
    (cut5_10_z_9s r 2 h8)
    (cut4_2_5_10s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_10_5_9s r h5)
    (cut9_2_z_10p r 4)
    (cut9_5_z_up r 4 2 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed26834 (r : Model) : Yes (asgn r) (seeds 26834) :=
  moveClause r 26834 (sparseMask 0x8f00ff0599068506ff09bf09c70a8b0b7531233127314d3215321932b732f9338b338d3547354935ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 2 5 4 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h16)
    (cut2_4_6_5s r h7)
    (cut2_10_6_us r 4 h14)
    (cut2_6_z_10s r 6 h13)
    (cut5_2_z_6s r 2 h15)
    (cut5_4_z_us r 2 5 h20)
    (cut5_10_z_us r 2 4 h18)
    (cut5_6_z_10s r 2 h9)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut4_10_5_us r 4 h11)
    (cut4_6_5_10s r h5)
    (cut10_2_z_up r 4 6)
    (cut10_5_z_up r 4 2)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h12)
    (cut6_5_10_us r 2 h8)
    (cut6_4_10_us r 5 h10)
    (cut6_10_z_us r 10 4 h17)

theorem seed26835 (r : Model) : Yes (asgn r) (seeds 26835) :=
  moveClause r 26835 (sparseMask 0x9300ff0599068507c709bf09cd0a8b0b7531633167318b321d322132b732fd339133933557355935f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 2 5 4 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_4_7_5s r h7)
    (cut2_10_7_us r 4 h14)
    (cut2_7_z_10s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_4_z_us r 2 5 h20)
    (cut5_10_z_us r 2 4 h18)
    (cut5_7_z_10s r 2 h9)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut4_10_5_us r 4 h11)
    (cut4_7_5_10s r h5)
    (cut10_2_z_up r 4 7)
    (cut10_5_z_up r 4 2)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h12)
    (cut7_5_10_us r 2 h8)
    (cut7_4_10_us r 5 h10)
    (cut7_10_z_us r 10 4 h17)

theorem seed26836 (r : Model) : Yes (asgn r) (seeds 26836) :=
  moveClause r 26836 (sparseMask 0x9700ff03ce059905d8068506be087909bf09d00a8b0b7531a131a531c5322532b733973567356935f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTestAlt r.q 2 5 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_4_8_5s r h7)
    (cut2_10_8_us r 4 h11)
    (cut2_8_z_10s r 8 h10)
    (cut5_2_z_8s r 2 h12)
    (cut5_4_z_us r 2 5 h16)
    (cut5_10_z_us r 2 4 h14)
    (cut5_8_z_10s r 2 h8)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut4_10_5_us r 4 h9)
    (cut4_8_5_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_5_z_up r 4 2)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h17)
    (cut8_5_10_up r 2 h19)
    (cut8_4_10_up r 5 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed26837 (r : Model) : Yes (asgn r) (seeds 26837) :=
  moveClause r 26837 (sparseMask 0x9b00ff05990685090f09bf0a8b0b7531d931dd31f9322932b7339b3577357935f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTestAlt r.q 2 5 4 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_4_9_5s r h7)
    (cut2_10_9_us r 4 h11)
    (cut2_9_z_10s r 9 h10)
    (cut5_2_z_9s r 2 h12)
    (cut5_4_z_us r 2 5 h16)
    (cut5_10_z_us r 2 4 h14)
    (cut5_9_z_10s r 2 h8)
    (cut4_2_5_9s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut4_10_5_us r 4 h9)
    (cut4_9_5_10s r h5)
    (cut10_2_z_up r 4 9)
    (cut10_5_z_up r 4 2)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)

theorem seed26838 (r : Model) : Yes (asgn r) (seeds 26838) :=
  moveClause r 26838 (sparseMask 0x31103ce069b06c106e7076f0791086908e3097d09d00a8b31c5320d321132193345337333f5358b3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7153 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_6_10_5s r h6)
    (cut2_8_10_6s r h5)
    (cut2_10_z_8s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_6_z_us r 2 5 h16)
    (cut5_8_z_6s r 2 h9)
    (cut5_10_z_8s r 2 h8)
    (cut6_2_z_10s r 5 h10)
    (cut6_5_z_us r 5 2 h18)
    (cut6_8_z_us r 5 6 h14)
    (cut6_10_z_8s r 5 h7)
    (cut8_2_z_10p r 6 h19)
    (cut8_5_z_us r 6 2 h17)
    (cut8_6_z_us r 6 5 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_5_z_up r 8 2)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)

theorem seed26839 (r : Model) : Yes (asgn r) (seeds 26839) :=
  moveClause r 26839 (sparseMask 0x38f03a703e2041904ea0655069b06d006e7076f079e090109610a8b0ad130e5314331c931cd324d32873289328d334935bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7177 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 5 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h18)
    (cut2_6_z_5s r 3 h14)
    (cut2_9_z_6s r 3 h13)
    (cut2_3_z_9s r 3 h12)
    (cut5_2_z_us r 2 3 h20)
    (cut5_6_z_us r 2 5 h16)
    (cut5_9_z_6s r 2 h6)
    (cut5_3_z_9s r 2 h8)
    (cut6_2_z_us r 5 3 h19)
    (cut6_5_z_us r 5 2 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut6_3_z_9s r 5 h7)
    (cut9_2_z_up r 6 3 h21)
    (cut9_5_z_up r 6 2 h23)
    (cut9_6_z_up r 6 5 h24)
    (cut9_3_z_up r 6 9 h22)
    (cut3_2_9_us r 3 h11)
    (cut3_5_9_us r 2 h9)
    (cut3_6_9_5s r h5)
    (cut3_9_z_6s r 9 h10)

theorem seed26840 (r : Model) : Yes (asgn r) (seeds 26840) :=
  moveClause r 26840 (sparseMask 0x2ff03e2069b06d006e7076f079e07c108560901096109690a8b31633167316f31e931ed3349337d337f33f933fb355b365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq7129 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h16)
    (cut2_6_7_5s r h6)
    (cut2_9_7_6s r h5)
    (cut2_7_z_9s r 7 h13)
    (cut5_2_z_7s r 2 h15)
    (cut5_6_z_us r 2 5 h19)
    (cut5_9_z_6s r 2 h11)
    (cut5_7_z_9s r 2 h10)
    (cut6_2_z_7s r 5 h14)
    (cut6_5_z_us r 5 2 h20)
    (cut6_9_z_us r 5 6 h18)
    (cut6_7_z_9s r 5 h8)
    (cut9_2_z_up r 6 7 h21)
    (cut9_5_z_up r 6 2 h22)
    (cut9_6_z_up r 6 5 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_2_9_us r 7 h12)
    (cut7_5_9_us r 2 h9)
    (cut7_6_9_us r 5 h7)
    (cut7_9_z_us r 9 6 h17)

theorem seed26841 (r : Model) : Yes (asgn r) (seeds 26841) :=
  moveClause r 26841 (sparseMask 0x311069b06d006e7076f079e0901096109810a8b31f9320d32113219334933873403358b3695) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7153 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 5 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h12)
    (cut2_6_10_5s r h6)
    (cut2_9_10_6s r h5)
    (cut2_10_z_9s r 10 h13)
    (cut5_2_z_10s r 2 h11)
    (cut5_6_z_us r 2 5 h15)
    (cut5_9_z_6s r 2 h9)
    (cut5_10_z_9s r 2 h8)
    (cut6_2_z_10s r 5 h10)
    (cut6_5_z_us r 5 2 h16)
    (cut6_9_z_us r 5 6 h14)
    (cut6_10_z_9s r 5 h7)
    (cut9_2_z_10p r 6)
    (cut9_5_z_up r 6 2 h17)
    (cut9_6_z_up r 6 5 h18)
    (cut9_10_z_up r 6 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_6_z_up r 9 5)
    (cut10_9_z_up r 9 6)

theorem seed26842 (r : Model) : Yes (asgn r) (seeds 26842) :=
  moveClause r 26842 (sparseMask 0x38f03a7041f0655069b06e7076f097509c70a8b0ad130e5314d31fd3201324f329f32a132a5334d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 2 5 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h18)
    (cut2_6_z_5s r 3 h14)
    (cut2_10_z_6s r 3 h13)
    (cut2_3_z_10s r 3 h12)
    (cut5_2_z_us r 2 3 h20)
    (cut5_6_z_us r 2 5 h16)
    (cut5_10_z_6s r 2 h6)
    (cut5_3_z_10s r 2 h8)
    (cut6_2_z_us r 5 3 h19)
    (cut6_5_z_us r 5 2 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_3_z_10s r 5 h7)
    (cut10_2_z_up r 6 3)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)
    (cut10_3_z_up r 6 10)
    (cut3_2_10_us r 3 h11)
    (cut3_5_10_us r 2 h9)
    (cut3_6_10_5s r h5)
    (cut3_10_z_6s r 10 h10)

theorem seed26843 (r : Model) : Yes (asgn r) (seeds 26843) :=
  moveClause r 26843 (sparseMask 0x30b069b06e7076f090f097509c70a8b31d931dd31e53229334d339b3411357b3683) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq7145 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTest r.q 2 5 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_6_9_5s r h6)
    (cut2_10_9_6s r h5)
    (cut2_9_z_10s r 9 h10)
    (cut5_2_z_9s r 2 h12)
    (cut5_6_z_us r 2 5 h15)
    (cut5_10_z_6s r 2 h9)
    (cut5_9_z_10s r 2 h8)
    (cut6_2_z_9s r 5 h11)
    (cut6_5_z_us r 5 2 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut6_9_z_10s r 5 h7)
    (cut10_2_z_up r 6 9)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)
    (cut10_9_z_up r 6 10)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)

theorem seed26844 (r : Model) : Yes (asgn r) (seeds 26844) :=
  moveClause r 26844 (sparseMask 0x311040d04c506af07b1082d099d09bf09cd0a8b0b15320d3211322132353259325b3265358d377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7154 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6708 r) rfl
  let h14 := neg h (eq6706 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 2 5 7 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h14)
    (cut2_7_10_5s r h7)
    (cut2_3_10_7s r h6)
    (cut2_10_z_us r 10 3 h17)
    (cut5_2_z_10s r 2 h13)
    (cut5_7_z_us r 2 5 h18)
    (cut5_3_z_7s r 2 h9)
    (cut5_10_z_us r 2 3 h16)
    (cut7_2_z_10s r 5 h12)
    (cut7_5_z_us r 5 2 h19)
    (cut7_3_z_us r 5 7 h20)
    (cut7_10_z_us r 5 3 h15)
    (cut3_2_7_10s r h5)
    (cut3_5_7_us r 2 h10)
    (cut3_7_z_5s r 7 h11)
    (cut3_10_7_us r 3 h8)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut10_7_z_up r 3 5)
    (cut10_3_z_up r 3 7)

theorem seed26845 (r : Model) : Yes (asgn r) (seeds 26845) :=
  moveClause r 26845 (sparseMask 0x311051505c706af07b1082d099d09bf09cd0a8b0b75320d3211322132b132c532c732d1358d37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq7154 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6708 r) rfl
  let h14 := neg h (eq6706 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 2 5 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h14)
    (cut2_7_10_5s r h7)
    (cut2_4_10_7s r h6)
    (cut2_10_z_us r 10 4 h17)
    (cut5_2_z_10s r 2 h13)
    (cut5_7_z_us r 2 5 h18)
    (cut5_4_z_7s r 2 h9)
    (cut5_10_z_us r 2 4 h16)
    (cut7_2_z_10s r 5 h12)
    (cut7_5_z_us r 5 2 h19)
    (cut7_4_z_us r 5 7 h20)
    (cut7_10_z_us r 5 4 h15)
    (cut4_2_7_10s r h5)
    (cut4_5_7_us r 2 h10)
    (cut4_7_z_5s r 7 h11)
    (cut4_10_7_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut10_7_z_up r 4 5)
    (cut10_4_z_up r 4 7)

theorem seed26846 (r : Model) : Yes (asgn r) (seeds 26846) :=
  moveClause r 26846 (sparseMask 0x30b03e206af06d006ed0781079e07b1082d083d0856090109690a8b314331d931dd31ed33493351335333e3357d37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7146 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h14)
    (cut2_7_9_5s r h7)
    (cut2_6_9_7s r h6)
    (cut2_9_z_6s r 9 h15)
    (cut5_2_z_9s r 2 h13)
    (cut5_7_z_us r 2 5 h18)
    (cut5_6_z_7s r 2 h10)
    (cut5_9_z_6s r 2 h11)
    (cut7_2_z_9s r 5 h12)
    (cut7_5_z_us r 5 2 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut6_2_7_9s r h5)
    (cut6_5_7_us r 2 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut6_9_7_us r 6 h8)
    (cut9_2_z_up r 6 9 h21)
    (cut9_5_z_up r 6 2 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut9_6_z_up r 6 7 h23)

theorem seed26847 (r : Model) : Yes (asgn r) (seeds 26847) :=
  moveClause r 26847 (sparseMask 0x31106af06ed078107b1082d083d097509cd0a8b314d320d32113221334d3351335333e7358d378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7154 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6708 r) rfl
  let h14 := neg h (eq6706 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 2 5 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h14)
    (cut2_7_10_5s r h7)
    (cut2_6_10_7s r h6)
    (cut2_10_z_6s r 10 h15)
    (cut5_2_z_10s r 2 h13)
    (cut5_7_z_us r 2 5 h18)
    (cut5_6_z_7s r 2 h10)
    (cut5_10_z_6s r 2 h11)
    (cut7_2_z_10s r 5 h12)
    (cut7_5_z_us r 5 2 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_10_z_us r 5 6 h16)
    (cut6_2_7_10s r h5)
    (cut6_5_7_us r 2 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut6_10_7_us r 6 h8)
    (cut10_2_z_up r 6 10)
    (cut10_5_z_up r 6 2)
    (cut10_7_z_up r 6 5)
    (cut10_6_z_up r 6 7)

theorem seed26848 (r : Model) : Yes (asgn r) (seeds 26848) :=
  moveClause r 26848 (sparseMask 0x38f03bd03d1041304d9065506af06c107b1082d084b086d08ef0a8b0ad130ef3177319131953261326f32713279335735b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq812 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTest r.q 2 5 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h20)
    (cut2_7_z_5s r 3 h14)
    (cut2_8_z_7s r 3 h13)
    (cut2_3_z_8s r 3 h12)
    (cut5_2_z_us r 2 3 h24)
    (cut5_7_z_us r 2 5 h17)
    (cut5_8_z_7s r 2 h6)
    (cut5_3_z_8s r 2 h8)
    (cut7_2_z_us r 5 3 h23)
    (cut7_5_z_us r 5 2 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut7_3_z_8s r 5 h7)
    (cut8_2_z_us r 7 3 h22)
    (cut8_5_z_us r 7 2 h18)
    (cut8_7_z_us r 7 5 h16)
    (cut8_3_z_us r 7 8 h21)
    (cut3_2_8_us r 3 h11)
    (cut3_5_8_us r 2 h9)
    (cut3_7_8_5s r h5)
    (cut3_8_z_7s r 8 h10)

theorem seed26849 (r : Model) : Yes (asgn r) (seeds 26849) :=
  moveClause r 26849 (sparseMask 0x38f03bd03e2041904ea065506af06d007b1082d0856090509690a8b0ad130ef318131c931cd3263328732893291335b35bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7178 r) rfl
  let h6 := neg h (eq6873 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h18)
    (cut2_7_z_5s r 3 h14)
    (cut2_9_z_7s r 3 h13)
    (cut2_3_z_9s r 3 h12)
    (cut5_2_z_us r 2 3 h20)
    (cut5_7_z_us r 2 5 h16)
    (cut5_9_z_7s r 2 h6)
    (cut5_3_z_9s r 2 h8)
    (cut7_2_z_us r 5 3 h19)
    (cut7_5_z_us r 5 2 h17)
    (cut7_9_z_us r 5 7 h15)
    (cut7_3_z_9s r 5 h7)
    (cut9_2_z_up r 7 3 h21)
    (cut9_5_z_up r 7 2 h23)
    (cut9_7_z_up r 7 5 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut3_2_9_us r 3 h11)
    (cut3_5_9_us r 2 h9)
    (cut3_7_9_5s r h5)
    (cut3_9_z_7s r 9 h10)

theorem seed26850 (r : Model) : Yes (asgn r) (seeds 26850) :=
  moveClause r 26850 (sparseMask 0x31106af06d007b1082d085609050969098109ca0a8b31f9320d32113221335b3387358d3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7154 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 5 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h11)
    (cut2_7_10_5s r h6)
    (cut2_9_10_7s r h5)
    (cut2_10_z_9s r 10 h12)
    (cut5_2_z_10s r 2 h10)
    (cut5_7_z_us r 2 5 h14)
    (cut5_9_z_7s r 2 h8)
    (cut5_10_z_9s r 2 h7)
    (cut7_2_z_10s r 5 h9)
    (cut7_5_z_us r 5 2 h15)
    (cut7_9_z_us r 5 7 h13)
    (cut7_10_z_9p r 5 h18)
    (cut9_2_z_10p r 7)
    (cut9_5_z_up r 7 2 h16)
    (cut9_7_z_up r 7 5 h17)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)

theorem seed26851 (r : Model) : Yes (asgn r) (seeds 26851) :=
  moveClause r 26851 (sparseMask 0x38f03bd041f065506af07b1082d097909cd0a8b0ad130ef318b31fd32013265329f32a132a9335f35c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 2 5 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h18)
    (cut2_7_z_5s r 3 h14)
    (cut2_10_z_7s r 3 h13)
    (cut2_3_z_10s r 3 h12)
    (cut5_2_z_us r 2 3 h20)
    (cut5_7_z_us r 2 5 h16)
    (cut5_10_z_7s r 2 h6)
    (cut5_3_z_10s r 2 h8)
    (cut7_2_z_us r 5 3 h19)
    (cut7_5_z_us r 5 2 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut7_3_z_10s r 5 h7)
    (cut10_2_z_up r 7 3)
    (cut10_5_z_up r 7 2)
    (cut10_7_z_up r 7 5)
    (cut10_3_z_up r 7 10)
    (cut3_2_10_us r 3 h11)
    (cut3_5_10_us r 2 h9)
    (cut3_7_10_5s r h5)
    (cut3_10_z_7s r 10 h10)

theorem seed26852 (r : Model) : Yes (asgn r) (seeds 26852) :=
  moveClause r 26852 (sparseMask 0x30b06af07b1082d090f0966097909cd0a8b31d931dd31ed3229335f339b357d377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq7146 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 5 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_9_us r 2 h12)
    (cut2_7_9_5s r h6)
    (cut2_10_9_7s r h5)
    (cut2_9_z_10s r 9 h9)
    (cut5_2_z_9s r 2 h11)
    (cut5_7_z_us r 2 5 h14)
    (cut5_10_z_7s r 2 h8)
    (cut5_9_z_10s r 2 h7)
    (cut7_2_z_9s r 5 h10)
    (cut7_5_z_us r 5 2 h15)
    (cut7_10_z_us r 5 7 h13)
    (cut7_9_z_10p r 5 h16)
    (cut10_2_z_up r 7 9)
    (cut10_5_z_up r 7 2)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)

theorem seed26853 (r : Model) : Yes (asgn r) (seeds 26853) :=
  moveClause r 26853 (sparseMask 0x2ff03bd03d1041304d906af06c107f3082d084b086508d508ef0a8b0b03316331673237326f327132773279355d37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7130 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 5 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_8_7_5s r h7)
    (cut2_3_7_8s r h6)
    (cut2_7_z_us r 7 3 h19)
    (cut5_2_z_7s r 2 h13)
    (cut5_8_z_us r 2 5 h16)
    (cut5_3_z_8s r 2 h10)
    (cut5_7_z_us r 2 3 h18)
    (cut8_2_z_us r 5 7 h23)
    (cut8_5_z_us r 5 2 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut8_7_z_us r 5 3 h17)
    (cut3_2_8_7s r h5)
    (cut3_5_8_us r 2 h11)
    (cut3_8_z_5s r 8 h12)
    (cut3_7_8_us r 3 h9)
    (cut7_2_z_us r 3 7 h24)
    (cut7_5_z_us r 3 2 h21)
    (cut7_8_z_us r 3 5 h15)
    (cut7_3_z_8s r 3 h8)

theorem seed26854 (r : Model) : Yes (asgn r) (seeds 26854) :=
  moveClause r 26854 (sparseMask 0x353038f03d1045b049704d9051b05db0655066d06c1086508d50a8b0ad10b4130f93199319d3237326b326d32b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq427 r) rfl
  fiveTest r.q 2 5 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h17)
    (cut2_8_z_5s r 3 h13)
    (cut2_4_z_8s r 3 h12)
    (cut2_3_z_us r 3 4 h21)
    (cut5_2_z_us r 2 3 h23)
    (cut5_8_z_us r 2 5 h14)
    (cut5_4_z_8s r 2 h5)
    (cut5_3_z_us r 2 4 h20)
    (cut8_2_z_us r 5 3 h22)
    (cut8_5_z_us r 5 2 h15)
    (cut8_4_z_us r 5 8 h18)
    (cut8_3_z_us r 5 4 h19)
    (cut4_2_8_us r 3 h11)
    (cut4_5_8_us r 2 h6)
    (cut4_8_z_5s r 8 h7)
    (cut4_3_8_us r 4 h8)
    (cut3_2_z_us r 4 3 h24)
    (cut3_5_z_us r 4 2 h16)
    (cut3_8_z_5s r 4 h10)
    (cut3_4_z_8s r 4 h9)

theorem seed26855 (r : Model) : Yes (asgn r) (seeds 26855) :=
  moveClause r 26855 (sparseMask 0x30b03d003e2051b05db05ec06c106d0086508d508f6092f0957096e0a8b0b7131d931dd32b332d332d532df357f38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7147 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_8_9_5s r h7)
    (cut2_4_9_8s r h6)
    (cut2_9_z_us r 9 4 h15)
    (cut5_2_z_9s r 2 h12)
    (cut5_8_z_us r 2 5 h16)
    (cut5_4_z_8s r 2 h9)
    (cut5_9_z_us r 2 4 h14)
    (cut8_2_z_9p r 5 h19)
    (cut8_5_z_us r 5 2 h17)
    (cut8_4_z_us r 5 8 h18)
    (cut8_9_z_up r 5 4 h24)
    (cut4_2_8_9s r h5)
    (cut4_5_8_us r 2 h10)
    (cut4_8_z_5s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_2_z_up r 4 9 h20)
    (cut9_5_z_up r 4 2 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed26856 (r : Model) : Yes (asgn r) (seeds 26856) :=
  moveClause r 26856 (sparseMask 0x31103ce051b05db06c1086508d5099d09bf09d00a8b0b75320d321132b332d332d532e1358f38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7155 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_8_10_5s r h7)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut5_2_z_10s r 2 h12)
    (cut5_8_z_us r 2 5 h16)
    (cut5_4_z_8s r 2 h9)
    (cut5_10_z_us r 2 4 h14)
    (cut8_2_z_10p r 5 h19)
    (cut8_5_z_us r 5 2 h17)
    (cut8_4_z_us r 5 8 h18)
    (cut8_10_z_up r 5 4 h20)
    (cut4_2_8_10s r h5)
    (cut4_5_8_us r 2 h10)
    (cut4_8_z_5s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut10_8_z_up r 4 5)
    (cut10_4_z_up r 4 8)

theorem seed26857 (r : Model) : Yes (asgn r) (seeds 26857) :=
  moveClause r 26857 (sparseMask 0x38f03d103e2041904d804ea065506c106d0086508d508f60909096e0a8b0ad130f931bd31c931cd327b32873289336f35bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h16)
    (cut2_8_z_5s r 3 h13)
    (cut2_9_z_8s r 3 h12)
    (cut2_3_z_9s r 3 h11)
    (cut5_2_z_us r 2 3 h18)
    (cut5_8_z_us r 2 5 h14)
    (cut5_9_z_8s r 2 h6)
    (cut5_3_z_9s r 2 h7)
    (cut8_2_z_us r 5 3 h17)
    (cut8_5_z_us r 5 2 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut8_3_z_9p r 5 h20)
    (cut9_2_z_up r 8 3 h19)
    (cut9_5_z_up r 8 2 h22)
    (cut9_8_z_up r 8 5 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_2_9_us r 3 h10)
    (cut3_5_9_us r 2 h8)
    (cut3_8_9_5s r h5)
    (cut3_9_z_8s r 9 h9)

theorem seed26858 (r : Model) : Yes (asgn r) (seeds 26858) :=
  moveClause r 26858 (sparseMask 0x31103ce06c106d0086508d508f60909096e09810a8b31f9320d3211336f3387358f3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h10)
    (cut2_8_10_5s r h6)
    (cut2_9_10_8s r h5)
    (cut2_10_z_9s r 10 h11)
    (cut5_2_z_10s r 2 h9)
    (cut5_8_z_us r 2 5 h12)
    (cut5_9_z_8s r 2 h8)
    (cut5_10_z_9s r 2 h7)
    (cut8_2_z_10p r 5 h14)
    (cut8_5_z_us r 5 2 h13)
    (cut8_9_z_up r 5 8 h17)
    (cut8_10_z_9p r 5)
    (cut9_2_z_10p r 8)
    (cut9_5_z_up r 8 2 h15)
    (cut9_8_z_up r 8 5 h16)
    (cut9_10_z_up r 8 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)

theorem seed26859 (r : Model) : Yes (asgn r) (seeds 26859) :=
  moveClause r 26859 (sparseMask 0x38f03d1041f04d6065506c1086508d5097d09d00a8b0ad130f931c531fd3201327d329f32a1337335cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h16)
    (cut2_8_z_5s r 3 h13)
    (cut2_10_z_8s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut5_2_z_us r 2 3 h18)
    (cut5_8_z_us r 2 5 h14)
    (cut5_10_z_8s r 2 h6)
    (cut5_3_z_10s r 2 h7)
    (cut8_2_z_us r 5 3 h17)
    (cut8_5_z_us r 5 2 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_3_z_10p r 5 h19)
    (cut10_2_z_up r 8 3)
    (cut10_5_z_up r 8 2)
    (cut10_8_z_up r 8 5)
    (cut10_3_z_up r 8 10)
    (cut3_2_10_us r 3 h10)
    (cut3_5_10_us r 2 h8)
    (cut3_8_10_5s r h5)
    (cut3_10_z_8s r 10 h9)

theorem seed26860 (r : Model) : Yes (asgn r) (seeds 26860) :=
  moveClause r 26860 (sparseMask 0x2ff03bd03e2041904ea06af06d007f3082d085608fd095709690a8b0b0331633167323932873289328f3291355f376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_9_7_5s r h7)
    (cut2_3_7_9s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut5_2_z_7s r 2 h13)
    (cut5_9_z_us r 2 5 h16)
    (cut5_3_z_9s r 2 h10)
    (cut5_7_z_us r 2 3 h17)
    (cut9_2_z_up r 5 7 h21)
    (cut9_5_z_up r 5 2 h23)
    (cut9_3_z_up r 5 9 h22)
    (cut9_7_z_up r 5 3 h24)
    (cut3_2_9_7s r h5)
    (cut3_5_9_us r 2 h11)
    (cut3_9_z_5s r 9 h12)
    (cut3_7_9_us r 3 h9)
    (cut7_2_z_us r 3 7 h20)
    (cut7_5_z_us r 3 2 h19)
    (cut7_9_z_us r 3 5 h15)
    (cut7_3_z_9s r 3 h8)

theorem seed26861 (r : Model) : Yes (asgn r) (seeds 26861) :=
  moveClause r 26861 (sparseMask 0x30503d103e2041904d804ea06c106d008a108d508f608fd0957096e0a8b0b0b31a131a53239328732893293356f382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 9 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_9_8_5s r h7)
    (cut2_3_8_9s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut5_2_z_8s r 2 h12)
    (cut5_9_z_us r 2 5 h14)
    (cut5_3_z_9s r 2 h9)
    (cut5_8_z_us r 2 3 h15)
    (cut9_2_z_up r 5 8 h19)
    (cut9_5_z_up r 5 2 h22)
    (cut9_3_z_up r 5 9 h21)
    (cut9_8_z_up r 5 3 h23)
    (cut3_2_9_8s r h5)
    (cut3_5_9_us r 2 h10)
    (cut3_9_z_5s r 9 h11)
    (cut3_8_9_us r 3 h8)
    (cut8_2_z_us r 3 8 h18)
    (cut8_5_z_us r 3 2 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut8_3_z_9p r 3 h20)

theorem seed26862 (r : Model) : Yes (asgn r) (seeds 26862) :=
  moveClause r 26862 (sparseMask 0x311041904ea06d008fd0957099d09bf0a8b0b15320d32113239328732893295359138b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7156 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_9_10_5s r h7)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut5_2_z_10s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut5_3_z_9s r 2 h9)
    (cut5_10_z_us r 2 3 h14)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h18)
    (cut9_3_z_up r 5 9 h17)
    (cut9_10_z_up r 5 3)
    (cut3_2_9_10s r h5)
    (cut3_5_9_us r 2 h10)
    (cut3_9_z_5s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut10_9_z_up r 3 5)
    (cut10_3_z_up r 3 9)

theorem seed26863 (r : Model) : Yes (asgn r) (seeds 26863) :=
  moveClause r 26863 (sparseMask 0x353038f03e2045b049704ea052105ec0655066d06d008fd09570a8b0ad10b41310331d131d532393283328532b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h16)
    (cut2_9_z_5s r 3 h13)
    (cut2_4_z_9s r 3 h12)
    (cut2_3_z_us r 3 4 h18)
    (cut5_2_z_us r 2 3 h19)
    (cut5_9_z_us r 2 5 h14)
    (cut5_4_z_9s r 2 h5)
    (cut5_3_z_us r 2 4 h17)
    (cut9_2_z_up r 5 3 h21)
    (cut9_5_z_up r 5 2 h24)
    (cut9_4_z_up r 5 9 h23)
    (cut9_3_z_up r 5 4 h22)
    (cut4_2_9_us r 3 h11)
    (cut4_5_9_us r 2 h6)
    (cut4_9_z_5s r 9 h7)
    (cut4_3_9_us r 4 h8)
    (cut3_2_z_us r 4 3 h20)
    (cut3_5_z_us r 4 2 h15)
    (cut3_9_z_5s r 4 h10)
    (cut3_4_z_9s r 4 h9)

theorem seed26864 (r : Model) : Yes (asgn r) (seeds 26864) :=
  moveClause r 26864 (sparseMask 0x2ff03bd03e2052105ec06af06d007f3082d085608fd095709690a8b0b633163316732b532e332e532eb32ed355f376f3771) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7396 r) rfl
  let h6 := neg h (eq7395 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_9_7_5s r h7)
    (cut2_4_7_9s r h6)
    (cut2_7_z_us r 7 4 h18)
    (cut5_2_z_7s r 2 h13)
    (cut5_9_z_us r 2 5 h16)
    (cut5_4_z_9s r 2 h10)
    (cut5_7_z_us r 2 4 h17)
    (cut9_2_z_up r 5 7 h21)
    (cut9_5_z_up r 5 2 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut4_2_9_7s r h5)
    (cut4_5_9_us r 2 h11)
    (cut4_9_z_5s r 9 h12)
    (cut4_7_9_us r 4 h9)
    (cut7_2_z_us r 4 7 h20)
    (cut7_5_z_us r 4 2 h19)
    (cut7_9_z_us r 4 5 h15)
    (cut7_4_z_9s r 4 h8)

theorem seed26865 (r : Model) : Yes (asgn r) (seeds 26865) :=
  moveClause r 26865 (sparseMask 0x30503d103e2052105da05ec06c106d008a108d508f608fd0957096e0a8b0b6b31a131a532b532e332e532ef356f38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_9_8_5s r h7)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut5_2_z_8s r 2 h12)
    (cut5_9_z_us r 2 5 h14)
    (cut5_4_z_9s r 2 h9)
    (cut5_8_z_us r 2 4 h15)
    (cut9_2_z_up r 5 8 h19)
    (cut9_5_z_up r 5 2 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut4_2_9_8s r h5)
    (cut4_5_9_us r 2 h10)
    (cut4_9_z_5s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_2_z_us r 4 8 h18)
    (cut8_5_z_us r 4 2 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed26866 (r : Model) : Yes (asgn r) (seeds 26866) :=
  moveClause r 26866 (sparseMask 0x311052105ec06d008fd0957099d09bf0a8b0b75320d321132b532e332e532f1359138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7156 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_9_10_5s r h7)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut5_2_z_10s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut5_4_z_9s r 2 h9)
    (cut5_10_z_us r 2 4 h14)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h18)
    (cut9_4_z_up r 5 9 h17)
    (cut9_10_z_up r 5 4)
    (cut4_2_9_10s r h5)
    (cut4_5_9_us r 2 h10)
    (cut4_9_z_5s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut10_9_z_up r 4 5)
    (cut10_4_z_up r 4 9)

theorem seed26867 (r : Model) : Yes (asgn r) (seeds 26867) :=
  moveClause r 26867 (sparseMask 0x38f03e2040704ea065506d006f9079e08fd095709610a8b0ad131033113311731e131e532453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 5 9 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h19)
    (cut2_9_z_5s r 3 h16)
    (cut2_6_z_9s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut5_2_z_us r 2 3 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut5_6_z_9s r 2 h7)
    (cut5_3_z_6s r 2 h10)
    (cut9_2_z_up r 5 3 h21)
    (cut9_5_z_up r 5 2 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut6_2_9_us r 3 h12)
    (cut6_5_9_us r 2 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut6_3_9_us r 6 h8)
    (cut3_2_6_us r 3 h14)
    (cut3_5_6_us r 2 h11)
    (cut3_9_6_5s r h5)
    (cut3_6_z_9s r 6 h9)

theorem seed26868 (r : Model) : Yes (asgn r) (seeds 26868) :=
  moveClause r 26868 (sparseMask 0x2ff03bd03e206af06d006f9079e07b5085608fd0957096109690a8b312f3163316733413377337933f933fb355f37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_9_7_5s r h7)
    (cut2_6_7_9s r h6)
    (cut2_7_z_6s r 7 h15)
    (cut5_2_z_7s r 2 h13)
    (cut5_9_z_us r 2 5 h18)
    (cut5_6_z_9s r 2 h11)
    (cut5_7_z_6s r 2 h12)
    (cut9_2_z_up r 5 7 h21)
    (cut9_5_z_up r 5 2 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut6_2_9_7s r h5)
    (cut6_5_9_us r 2 h10)
    (cut6_9_z_us r 9 5 h17)
    (cut6_7_9_us r 6 h9)
    (cut7_2_z_us r 6 7 h20)
    (cut7_5_z_us r 6 2 h19)
    (cut7_9_z_us r 6 5 h16)
    (cut7_6_z_9s r 6 h8)

theorem seed26869 (r : Model) : Yes (asgn r) (seeds 26869) :=
  moveClause r 26869 (sparseMask 0x30503d103e206c106d006f90790079e086908f608fd09570961096e0a8b313931a131a533453377337933ff356f383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_9_8_5s r h7)
    (cut2_6_8_9s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut5_2_z_8s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut5_6_z_9s r 2 h10)
    (cut5_8_z_6s r 2 h11)
    (cut9_2_z_up r 5 8 h19)
    (cut9_5_z_up r 5 2 h20)
    (cut9_6_z_up r 5 9 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut6_2_9_8s r h5)
    (cut6_5_9_us r 2 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_8_9_us r 6 h8)
    (cut8_2_z_us r 6 8 h18)
    (cut8_5_z_us r 6 2 h17)
    (cut8_9_z_up r 6 5 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed26870 (r : Model) : Yes (asgn r) (seeds 26870) :=
  moveClause r 26870 (sparseMask 0x31106d006f9079e08fd0957096109750a8b314d320d3211334d337733793403359138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7156 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 5 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h13)
    (cut2_9_10_5s r h7)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut5_2_z_10s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut5_6_z_9s r 2 h10)
    (cut5_10_z_6s r 2 h11)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h17)
    (cut9_6_z_up r 5 9 h18)
    (cut9_10_z_up r 5 6)
    (cut6_2_9_10s r h5)
    (cut6_5_9_us r 2 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_10_9_us r 6 h8)
    (cut10_2_z_up r 6 10)
    (cut10_5_z_up r 6 2)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)

theorem seed26871 (r : Model) : Yes (asgn r) (seeds 26871) :=
  moveClause r 26871 (sparseMask 0x38f03e2040d04ea065506d007c1085608fd095709690a8b0ad131033153315731e931ed3259325b328f3291337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 5 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h19)
    (cut2_9_z_5s r 3 h16)
    (cut2_7_z_9s r 3 h13)
    (cut2_3_z_7s r 3 h15)
    (cut5_2_z_us r 2 3 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut5_7_z_9s r 2 h7)
    (cut5_3_z_7s r 2 h10)
    (cut9_2_z_up r 5 3 h21)
    (cut9_5_z_up r 5 2 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut9_3_z_up r 5 7 h22)
    (cut7_2_9_us r 3 h12)
    (cut7_5_9_us r 2 h6)
    (cut7_9_z_us r 9 5 h17)
    (cut7_3_9_us r 7 h8)
    (cut3_2_7_us r 3 h14)
    (cut3_5_7_us r 2 h11)
    (cut3_9_7_5s r h5)
    (cut3_7_z_9s r 7 h9)

theorem seed26872 (r : Model) : Yes (asgn r) (seeds 26872) :=
  moveClause r 26872 (sparseMask 0x31103b806d007c1085608fd09570969097909ca0a8b318b320d3211335f337d337f359138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 5 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h11)
    (cut2_9_10_5s r h6)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h12)
    (cut5_2_z_10s r 2 h10)
    (cut5_9_z_us r 2 5 h14)
    (cut5_7_z_9s r 2 h8)
    (cut5_10_z_7s r 2 h9)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h16)
    (cut9_7_z_up r 5 9 h17)
    (cut9_10_z_up r 5 7)
    (cut7_2_9_10p r h15)
    (cut7_5_9_us r 2 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_2_z_up r 7 10)
    (cut10_5_z_up r 7 2)
    (cut10_9_z_up r 7 5)
    (cut10_7_z_up r 7 9)

theorem seed26873 (r : Model) : Yes (asgn r) (seeds 26873) :=
  moveClause r 26873 (sparseMask 0x38f03d003e2041304d804ea065506c006d0087308f608fd0957096e0a8b0ad131033191319531f1326f32713293338335b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h15)
    (cut2_9_z_5s r 3 h13)
    (cut2_8_z_9s r 3 h10)
    (cut2_3_z_8s r 3 h12)
    (cut5_2_z_us r 2 3 h16)
    (cut5_9_z_us r 2 5 h14)
    (cut5_8_z_9s r 2 h6)
    (cut5_3_z_8s r 2 h8)
    (cut9_2_z_up r 5 3 h18)
    (cut9_5_z_up r 5 2 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut9_3_z_up r 5 8 h20)
    (cut8_2_9_up r 3 h17)
    (cut8_5_9_up r 2 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_2_8_us r 3 h11)
    (cut3_5_8_us r 2 h9)
    (cut3_9_8_5s r h5)
    (cut3_8_z_9s r 8 h7)

theorem seed26874 (r : Model) : Yes (asgn r) (seeds 26874) :=
  moveClause r 26874 (sparseMask 0x31106c006d0087308f608fd0957096e097d0a8b31c5320d321133733383359138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 5 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_10_us r 2 h10)
    (cut2_9_10_5s r h6)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h11)
    (cut5_2_z_10s r 2 h9)
    (cut5_9_z_us r 2 5 h12)
    (cut5_8_z_9s r 2 h7)
    (cut5_10_z_8s r 2 h8)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h14)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut8_2_9_10p r )
    (cut8_5_9_up r 2 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_5_z_up r 8 2)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)

theorem seed26875 (r : Model) : Yes (asgn r) (seeds 26875) :=
  moveClause r 26875 (sparseMask 0x38f03e2041f065506d008fd095709810a8b0ad1310331f931fd32013295329f32a1338735cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h15)
    (cut2_9_z_5s r 3 h13)
    (cut2_10_z_9s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut5_2_z_us r 2 3 h16)
    (cut5_9_z_us r 2 5 h14)
    (cut5_10_z_9s r 2 h6)
    (cut5_3_z_10s r 2 h7)
    (cut9_2_z_up r 5 3 h17)
    (cut9_5_z_up r 5 2 h18)
    (cut9_10_z_up r 5 9)
    (cut9_3_z_10p r 5)
    (cut10_2_z_up r 9 3)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)
    (cut10_3_z_up r 9 10)
    (cut3_2_10_us r 3 h10)
    (cut3_5_10_us r 2 h8)
    (cut3_9_10_5s r h5)
    (cut3_10_z_9s r 10 h9)

theorem seed26876 (r : Model) : Yes (asgn r) (seeds 26876) :=
  moveClause r 26876 (sparseMask 0x2f903e206d006ff08fd095709810a8b31233127321532193387338b338d34033411354f3683) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq7123 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h15)
    (cut2_9_6_5s r h6)
    (cut2_10_6_9s r h5)
    (cut2_6_z_10s r 6 h13)
    (cut5_2_z_6s r 2 h14)
    (cut5_9_z_us r 2 5 h16)
    (cut5_10_z_9s r 2 h11)
    (cut5_6_z_10s r 2 h10)
    (cut9_2_z_up r 5 6 h17)
    (cut9_5_z_up r 5 2 h18)
    (cut9_10_z_up r 5 9)
    (cut9_6_z_10p r 5)
    (cut10_2_z_up r 9 6)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)
    (cut10_6_z_up r 9 10)
    (cut6_2_10_us r 6 h12)
    (cut6_5_10_us r 2 h9)
    (cut6_9_10_us r 5 h7)
    (cut6_10_z_9s r 10 h8)

theorem seed26877 (r : Model) : Yes (asgn r) (seeds 26877) :=
  moveClause r 26877 (sparseMask 0x375038f041f0563059906550685097109bf0a8b0adf0b33310d31fd3201323b329b329d329f32a132b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6780 r) rfl
  let h7 := neg h (eq6779 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 2 5 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_z_us r 4 2 h16)
    (cut2_10_z_5s r 4 h13)
    (cut2_3_z_10s r 4 h12)
    (cut2_4_z_us r 4 3 h18)
    (cut5_2_z_us r 2 4 h19)
    (cut5_10_z_us r 2 5 h14)
    (cut5_3_z_10s r 2 h6)
    (cut5_4_z_us r 2 3 h17)
    (cut10_2_z_up r 5 4)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut10_4_z_up r 5 3)
    (cut3_2_10_us r 4 h11)
    (cut3_5_10_us r 2 h7)
    (cut3_10_z_5s r 10 h10)
    (cut3_4_10_us r 3 h9)
    (cut4_2_z_us r 3 4 h20)
    (cut4_5_z_us r 3 2 h15)
    (cut4_10_z_5s r 3 h5)
    (cut4_3_z_10s r 3 h8)

theorem seed26878 (r : Model) : Yes (asgn r) (seeds 26878) :=
  moveClause r 26878 (sparseMask 0x2f903a7041f069b072f076f097109bf09c70a8b0af931233127323b329f32a132a332a5355136853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 5 10 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h14)
    (cut2_10_6_5s r h7)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h18)
    (cut5_2_z_6s r 2 h13)
    (cut5_10_z_us r 2 5 h16)
    (cut5_3_z_10s r 2 h10)
    (cut5_6_z_us r 2 3 h17)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut3_2_10_6s r h5)
    (cut3_5_10_us r 2 h11)
    (cut3_10_z_5s r 10 h12)
    (cut3_6_10_us r 3 h9)
    (cut6_2_z_us r 3 6 h20)
    (cut6_5_z_us r 3 2 h19)
    (cut6_10_z_us r 3 5 h15)
    (cut6_3_z_10s r 3 h8)

theorem seed26879 (r : Model) : Yes (asgn r) (seeds 26879) :=
  moveClause r 26879 (sparseMask 0x2ff03bd041f06af07f3082d097109bf09cd0a8b0b0331633167323b329f32a132a732a93561377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 5 10 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_10_7_5s r h7)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut5_2_z_7s r 2 h13)
    (cut5_10_z_us r 2 5 h16)
    (cut5_3_z_10s r 2 h10)
    (cut5_7_z_us r 2 3 h17)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut3_2_10_7s r h5)
    (cut3_5_10_us r 2 h11)
    (cut3_10_z_5s r 10 h12)
    (cut3_7_10_us r 3 h9)
    (cut7_2_z_us r 3 7 h20)
    (cut7_5_z_us r 3 2 h19)
    (cut7_10_z_us r 3 5 h15)
    (cut7_3_z_10s r 3 h8)

end ElevenFiveSAT
