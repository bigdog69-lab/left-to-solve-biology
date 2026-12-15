import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed29920 (r : Model) : Yes (asgn r) (seeds 29920) :=
  moveClause r 29920 (sparseMask 0x970117018f01ab03d1052b05c705db06ed0781079107cb081b083d084b086908ef09d10b230b633095309b31293131313531393199319d31b131b532bf32c932cb33df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6650 r) rfl
  let h15 := neg h (eq6648 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6598 r) rfl
  let h18 := neg h (eq6596 r) rfl
  let h19 := neg h (eq6592 r) rfl
  let h20 := neg h (eq6521 r) rfl
  let h21 := neg h (eq6518 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1063 r) rfl
  let h24 := neg h (eq1056 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq751 r) rfl
  let h30 := neg h (eq741 r) rfl
  let h31 := neg h (eq663 r) rfl
  let h32 := neg h (eq490 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 2 0 4 7 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h20)
    (cut2_4_8_us r 0 h15)
    (cut2_7_8_us r 4 h13)
    (cut2_6_8_7s r h7)
    (cut2_8_z_6s r 8 h16)
    (cut0_2_z_8s r 2 h21)
    (cut0_4_z_us r 2 0 h31)
    (cut0_7_z_us r 2 4 h26)
    (cut0_6_z_7s r 2 h19)
    (cut0_8_z_6s r 2 h17)
    (cut4_2_z_8s r 0 h14)
    (cut4_0_z_us r 0 2 h35)
    (cut4_7_z_us r 0 4 h25)
    (cut4_6_z_7s r 0 h10)
    (cut4_8_z_6s r 0 h11)
    (cut7_2_z_8s r 4 h12)
    (cut7_0_z_us r 4 2 h34)
    (cut7_4_z_us r 4 0 h30)
    (cut7_6_z_us r 4 7 h28)
    (cut7_8_z_us r 4 6 h22)
    (cut6_2_7_8s r h6)
    (cut6_0_7_us r 2 h18)
    (cut6_4_7_us r 0 h9)
    (cut6_7_z_us r 7 4 h24)
    (cut6_8_7_us r 6 h8)
    (cut8_2_z_us r 6 8 h32)
    (cut8_0_z_us r 6 2 h33)
    (cut8_4_z_us r 6 0 h29)
    (cut8_7_z_us r 6 4 h23)
    (cut8_6_z_us r 6 7 h27)

theorem seed29921 (r : Model) : Yes (asgn r) (seeds 29921) :=
  moveClause r 29921 (sparseMask 0x8f0117016d01ab03a703d1052b05b105db061506c106e70791087d08c508d508e309d10b230b6b307d308330e130e530f330fb311b311f313932af32d332d5336333653669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6787 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6558 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6509 r) rfl
  let h21 := neg h (eq6506 r) rfl
  let h22 := neg h (eq1139 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq469 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 2 0 4 8 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_6_us r 2 h20)
    (cut2_4_6_us r 0 h15)
    (cut2_8_6_us r 4 h13)
    (cut2_5_6_8s r h7)
    (cut2_6_z_5s r 6 h18)
    (cut0_2_z_6s r 2 h21)
    (cut0_4_z_us r 2 0 h30)
    (cut0_8_z_us r 2 4 h25)
    (cut0_5_z_8s r 2 h17)
    (cut0_6_z_5s r 2 h19)
    (cut4_2_z_6s r 0 h14)
    (cut4_0_z_us r 0 2 h35)
    (cut4_8_z_us r 0 4 h24)
    (cut4_5_z_8s r 0 h11)
    (cut4_6_z_5s r 0 h12)
    (cut8_2_z_us r 4 6 h31)
    (cut8_0_z_us r 4 2 h33)
    (cut8_4_z_us r 4 0 h28)
    (cut8_5_z_us r 4 8 h27)
    (cut8_6_z_us r 4 5 h26)
    (cut5_2_8_6s r h6)
    (cut5_0_8_us r 2 h16)
    (cut5_4_8_us r 0 h10)
    (cut5_8_z_us r 8 4 h23)
    (cut5_6_8_us r 5 h9)
    (cut6_2_z_us r 5 6 h32)
    (cut6_0_z_us r 5 2 h34)
    (cut6_4_z_us r 5 0 h29)
    (cut6_8_z_us r 5 4 h22)
    (cut6_5_z_8s r 5 h8)

theorem seed29922 (r : Model) : Yes (asgn r) (seeds 29922) :=
  moveClause r 29922 (sparseMask 0x93011701ab03d1052b05db07c70848087d08c508ec097d09cc09d009d10b230b6b3089308f315b315f31773185318d31c1321d322132e132fb32fd3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6668 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6619 r) rfl
  let h17 := neg h (eq6617 r) rfl
  let h18 := neg h (eq6515 r) rfl
  let h19 := neg h (eq6512 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 4 8 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_7_us r 2 h18)
    (cut2_4_7_us r 0 h17)
    (cut2_8_7_us r 4 h15)
    (cut2_10_7_8s r h6)
    (cut2_7_z_10s r 7 h11)
    (cut0_2_z_7s r 2 h19)
    (cut0_4_z_us r 2 0 h23)
    (cut0_8_z_us r 2 4 h21)
    (cut0_10_z_8s r 2 h12)
    (cut0_7_z_10s r 2 h14)
    (cut4_2_z_7s r 0 h16)
    (cut4_0_z_us r 0 2 h26)
    (cut4_8_z_us r 0 4 h20)
    (cut4_10_z_8s r 0 h9)
    (cut4_7_z_10s r 0 h8)
    (cut8_2_z_us r 4 7 h24)
    (cut8_0_z_us r 4 2 h25)
    (cut8_4_z_us r 4 0 h22)
    (cut8_10_z_up r 4 8 h30)
    (cut8_7_z_10p r 4 h27)
    (cut10_2_z_up r 8 7)
    (cut10_0_z_up r 8 2)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h10)
    (cut7_0_10_us r 2 h13)
    (cut7_4_10_us r 0 h7)
    (cut7_8_10_up r 4 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed29923 (r : Model) : Yes (asgn r) (seeds 29923) :=
  moveClause r 29923 (sparseMask 0x9b011701ab03d0052b05db087d08c5090f097d09d009d10b230b6b30a130a731c131d131d531f131f3322932e133013841) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6527 r) rfl
  let h16 := neg h (eq6524 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq751 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := neg h (eq141 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 4 8 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_9_us r 2 h15)
    (cut2_4_9_us r 0 h13)
    (cut2_8_9_us r 4 h11)
    (cut2_10_9_8s r h6)
    (cut2_9_z_10s r 9 h9)
    (cut0_2_z_9s r 2 h16)
    (cut0_4_z_us r 2 0 h20)
    (cut0_8_z_us r 2 4 h18)
    (cut0_10_z_8s r 2 h14)
    (cut0_9_z_10s r 2 h10)
    (cut4_2_z_9s r 0 h12)
    (cut4_0_z_us r 0 2 h22)
    (cut4_8_z_us r 0 4 h17)
    (cut4_10_z_8s r 0 h8)
    (cut4_9_z_10s r 0 h7)
    (cut8_2_z_9p r 4 h23)
    (cut8_0_z_us r 4 2 h21)
    (cut8_4_z_us r 4 0 h19)
    (cut8_10_z_up r 4 8 h24)
    (cut8_9_z_10p r 4)
    (cut10_2_z_up r 8 9)
    (cut10_0_z_up r 8 2)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_4_10_up r 0)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed29924 (r : Model) : Yes (asgn r) (seeds 29924) :=
  moveClause r 29924 (sparseMask 0x97011701ab01c003d103e2052b05db05ec06f90790079e086908f60913094b0961096e09d10b230b713095309b31353139313d31453199319d31bd32bf32e732e933ff383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq1078 r) rfl
  let h6 := neg h (eq7498 r) rfl
  let h7 := neg h (eq7497 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6606 r) rfl
  let h16 := neg h (eq6602 r) rfl
  let h17 := neg h (eq6600 r) rfl
  let h18 := neg h (eq6598 r) rfl
  let h19 := neg h (eq6521 r) rfl
  let h20 := neg h (eq6518 r) rfl
  let h21 := neg h (eq1202 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq663 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 4 9 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h19)
    (cut2_4_8_us r 0 h14)
    (cut2_9_8_us r 4 h12)
    (cut2_6_8_9s r h7)
    (cut2_8_z_6s r 8 h17)
    (cut0_2_z_8s r 2 h20)
    (cut0_4_z_us r 2 0 h25)
    (cut0_9_z_us r 2 4 h23)
    (cut0_6_z_9s r 2 h16)
    (cut0_8_z_6s r 2 h18)
    (cut4_2_z_8s r 0 h13)
    (cut4_0_z_us r 0 2 h28)
    (cut4_9_z_us r 0 4 h22)
    (cut4_6_z_9s r 0 h10)
    (cut4_8_z_6s r 0 h11)
    (cut9_2_z_up r 4 8 h30)
    (cut9_0_z_up r 4 2 h29)
    (cut9_4_z_up r 4 0 h31)
    (cut9_6_z_up r 4 9 h33)
    (cut9_8_z_up r 4 6 h34)
    (cut6_2_9_8s r h6)
    (cut6_0_9_us r 2 h15)
    (cut6_4_9_us r 0 h9)
    (cut6_9_z_us r 9 4 h21)
    (cut6_8_9_us r 6 h8)
    (cut8_2_z_us r 6 8 h26)
    (cut8_0_z_us r 6 2 h27)
    (cut8_4_z_us r 6 0 h24)
    (cut8_9_z_up r 6 4 h35)
    (cut8_6_z_9p r 6 h32)

theorem seed29925 (r : Model) : Yes (asgn r) (seeds 29925) :=
  moveClause r 29925 (sparseMask 0x97011701ab01c003bc03d103e2052b05db05ec07c1084a0856086d08ee08f60913094b0969096e09d10b230b713095309b31733177317b31833199319d31bd32cd32eb32ed383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq479 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 4 9 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_8_us r 2 h17)
    (cut2_4_8_us r 0 h12)
    (cut2_9_8_us r 4 h10)
    (cut2_7_8_9s r h6)
    (cut2_8_z_7s r 8 h15)
    (cut0_2_z_8s r 2 h18)
    (cut0_4_z_us r 2 0 h23)
    (cut0_9_z_us r 2 4 h21)
    (cut0_7_z_9s r 2 h14)
    (cut0_8_z_7s r 2 h16)
    (cut4_2_z_8s r 0 h11)
    (cut4_0_z_us r 0 2 h26)
    (cut4_9_z_us r 0 4 h20)
    (cut4_7_z_9s r 0 h8)
    (cut4_8_z_7s r 0 h9)
    (cut9_2_z_up r 4 8 h29)
    (cut9_0_z_up r 4 2 h27)
    (cut9_4_z_up r 4 0 h30)
    (cut9_7_z_up r 4 9 h32)
    (cut9_8_z_up r 4 7 h34)
    (cut7_2_9_8p r h28)
    (cut7_0_9_us r 2 h13)
    (cut7_4_9_us r 0 h7)
    (cut7_9_z_us r 9 4 h19)
    (cut7_8_9_up r 7 h33)
    (cut8_2_z_us r 7 8 h24)
    (cut8_0_z_us r 7 2 h25)
    (cut8_4_z_us r 7 0 h22)
    (cut8_9_z_up r 7 4 h35)
    (cut8_7_z_9p r 7 h31)

theorem seed29926 (r : Model) : Yes (asgn r) (seeds 29926) :=
  moveClause r 29926 (sparseMask 0x97011701a601c003ce03e2052b05d805ec08790913094b098109d10b230b713095309b3199319d31bd31bf31f5322532f132ff3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6521 r) rfl
  let h16 := neg h (eq6518 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq759 r) rfl
  sixTest r.q 2 0 4 9 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h15)
    (cut2_4_8_us r 0 h14)
    (cut2_9_8_us r 4 h12)
    (cut2_10_8_9s r h6)
    (cut2_8_z_10s r 8 h9)
    (cut0_2_z_8s r 2 h16)
    (cut0_4_z_us r 2 0 h19)
    (cut0_9_z_us r 2 4 h18)
    (cut0_10_z_9s r 2 h10)
    (cut0_8_z_10s r 2 h11)
    (cut4_2_z_8s r 0 h13)
    (cut4_0_z_us r 0 2 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut4_10_z_9s r 0 h8)
    (cut4_8_z_10s r 0 h7)
    (cut9_2_z_up r 4 8 h24)
    (cut9_0_z_up r 4 2 h22)
    (cut9_4_z_up r 4 0 h26)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_2_z_up r 9 8)
    (cut10_0_z_up r 9 2)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_2_10_up r 8 h23)
    (cut8_0_10_up r 2 h21)
    (cut8_4_10_up r 0 h25)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed29927 (r : Model) : Yes (asgn r) (seeds 29927) :=
  moveClause r 29927 (sparseMask 0x930117018f03bd052b05c7062107b1098509b509bf09cd09d10b230b753089308f30eb30ef3107310f315b315f318b32b132f332f53391339337873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7408 r) rfl
  let h7 := neg h (eq7407 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq6579 r) rfl
  let h17 := neg h (eq6575 r) rfl
  let h18 := neg h (eq6563 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1249 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1220 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 2 0 4 10 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h20)
    (cut2_4_7_us r 0 h15)
    (cut2_10_7_us r 4 h13)
    (cut2_5_7_10s r h7)
    (cut2_7_z_5s r 7 h18)
    (cut0_2_z_7s r 2 h21)
    (cut0_4_z_us r 2 0 h27)
    (cut0_10_z_us r 2 4 h25)
    (cut0_5_z_10s r 2 h17)
    (cut0_7_z_5s r 2 h19)
    (cut4_2_z_7s r 0 h14)
    (cut4_0_z_us r 0 2 h30)
    (cut4_10_z_us r 0 4 h24)
    (cut4_5_z_10s r 0 h11)
    (cut4_7_z_5s r 0 h12)
    (cut10_2_z_up r 4 7)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut5_2_10_7s r h6)
    (cut5_0_10_us r 2 h16)
    (cut5_4_10_us r 0 h10)
    (cut5_10_z_us r 10 4 h23)
    (cut5_7_10_us r 5 h9)
    (cut7_2_z_us r 5 7 h28)
    (cut7_0_z_us r 5 2 h29)
    (cut7_4_z_us r 5 0 h26)
    (cut7_10_z_us r 5 4 h22)
    (cut7_5_z_10s r 5 h8)

theorem seed29928 (r : Model) : Yes (asgn r) (seeds 29928) :=
  moveClause r 29928 (sparseMask 0x930117018f03bd052b05c706ff07b5098509b509c709cd09d10b230b753089308f312b312f3147314f315b315f318b32bd32f732f934073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7410 r) rfl
  let h7 := neg h (eq7409 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6595 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1220 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 2 0 4 10 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h20)
    (cut2_4_7_us r 0 h15)
    (cut2_10_7_us r 4 h13)
    (cut2_6_7_10s r h7)
    (cut2_7_z_6s r 7 h18)
    (cut0_2_z_7s r 2 h21)
    (cut0_4_z_us r 2 0 h27)
    (cut0_10_z_us r 2 4 h25)
    (cut0_6_z_10s r 2 h17)
    (cut0_7_z_6s r 2 h19)
    (cut4_2_z_7s r 0 h14)
    (cut4_0_z_us r 0 2 h30)
    (cut4_10_z_us r 0 4 h24)
    (cut4_6_z_10s r 0 h11)
    (cut4_7_z_6s r 0 h12)
    (cut10_2_z_up r 4 7)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut6_2_10_7s r h6)
    (cut6_0_10_us r 2 h16)
    (cut6_4_10_us r 0 h10)
    (cut6_10_z_us r 10 4 h23)
    (cut6_7_10_us r 6 h9)
    (cut7_2_z_us r 6 7 h28)
    (cut7_0_z_us r 6 2 h29)
    (cut7_4_z_us r 6 0 h26)
    (cut7_10_z_us r 6 4 h22)
    (cut7_6_z_10s r 6 h8)

theorem seed29929 (r : Model) : Yes (asgn r) (seeds 29929) :=
  moveClause r 29929 (sparseMask 0x9b014501ab01c001df028102c302d403d003e20625063d06c106d0087d08d508f60909096e09d10a410b81306f307530a130a730f731b931bd31d931dd31f1336f3517351b351d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7098 r) rfl
  let h7 := neg h (eq7097 r) rfl
  let h8 := neg h (eq7095 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6524 r) rfl
  let h18 := neg h (eq6502 r) rfl
  let h19 := neg h (eq6499 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq800 r) rfl
  let h24 := neg h (eq788 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq322 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq164 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 5 1 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_9_us r 2 h16)
    (cut2_5_9_us r 0 h12)
    (cut2_1_9_5s r h6)
    (cut2_8_9_us r 1 h10)
    (cut2_9_z_8s r 9 h13)
    (cut0_2_z_9s r 2 h17)
    (cut0_5_z_us r 2 0 h24)
    (cut0_1_z_5s r 2 h19)
    (cut0_8_z_us r 2 1 h21)
    (cut0_9_z_8s r 2 h14)
    (cut5_2_z_9s r 0 h11)
    (cut5_0_z_us r 0 2 h28)
    (cut5_1_z_us r 0 5 h26)
    (cut5_8_z_us r 0 1 h20)
    (cut5_9_z_8s r 0 h9)
    (cut1_2_5_9s r h7)
    (cut1_0_5_us r 2 h18)
    (cut1_5_z_us r 5 0 h23)
    (cut1_8_5_us r 1 h15)
    (cut1_9_5_8s r h8)
    (cut8_2_z_9p r 1 h31)
    (cut8_0_z_us r 1 2 h27)
    (cut8_5_z_us r 1 0 h22)
    (cut8_1_z_us r 1 5 h25)
    (cut8_9_z_up r 1 8 h35)
    (cut9_2_z_up r 8 9 h32)
    (cut9_0_z_up r 8 2 h29)
    (cut9_5_z_up r 8 0 h33)
    (cut9_1_z_up r 8 5 h30)
    (cut9_8_z_up r 8 1 h34)

theorem seed29930 (r : Model) : Yes (asgn r) (seeds 29930) :=
  moveClause r 29930 (sparseMask 0x97014501aa01c003d003e20401049704d804ea0625066d06c006d0087308f609130957096e09d10b110b81307330793095309b31a131a531b731bd31f1323933833563356535bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6663 r) rfl
  let h14 := neg h (eq6654 r) rfl
  let h15 := neg h (eq6652 r) rfl
  let h16 := neg h (eq6521 r) rfl
  let h17 := neg h (eq6518 r) rfl
  let h18 := neg h (eq6504 r) rfl
  let h19 := neg h (eq6501 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq824 r) rfl
  let h23 := neg h (eq788 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq164 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq489 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq621 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 5 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h16)
    (cut2_5_8_us r 0 h15)
    (cut2_3_8_5s r h8)
    (cut2_9_8_us r 3 h12)
    (cut2_8_z_9s r 8 h11)
    (cut0_2_z_8s r 2 h17)
    (cut0_5_z_us r 2 0 h23)
    (cut0_3_z_5s r 2 h19)
    (cut0_9_z_us r 2 3 h21)
    (cut0_8_z_9s r 2 h13)
    (cut5_2_z_8s r 0 h14)
    (cut5_0_z_us r 0 2 h25)
    (cut5_3_z_us r 0 5 h24)
    (cut5_9_z_us r 0 3 h20)
    (cut5_8_z_9s r 0 h9)
    (cut3_2_5_8s r h7)
    (cut3_0_5_us r 2 h18)
    (cut3_5_z_us r 5 0 h22)
    (cut3_9_5_us r 3 h10)
    (cut3_8_5_9s r h6)
    (cut9_2_z_up r 3 8 h29)
    (cut9_0_z_up r 3 2 h27)
    (cut9_5_z_up r 3 0 h33)
    (cut9_3_z_up r 3 5 h31)
    (cut9_8_z_up r 3 9 h34)
    (cut8_2_9_up r 8 h28)
    (cut8_0_9_up r 2 h26)
    (cut8_5_9_up r 0 h32)
    (cut8_3_9_up r 5 h30)
    (cut8_9_z_up r 9 3 h35)

theorem seed29931 (r : Model) : Yes (asgn r) (seeds 29931) :=
  moveClause r 29931 (sparseMask 0x97018f01aa01c003d003e2051505c705da05ec07cb081b084a0856087308ee08f609130969096e09d10b710c0b3095309b30bf30c131b131b531b731bd31f132cf375b375d37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7447 r) rfl
  let h7 := neg h (eq7386 r) rfl
  let h8 := neg h (eq7385 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6660 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq999 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq201 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq498 r) rfl
  let h29 := pos h (eq750 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 0 7 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_0_8_us r 2 h17)
    (cut2_7_8_us r 0 h14)
    (cut2_4_8_7s r h8)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h10)
    (cut0_2_z_8s r 2 h18)
    (cut0_7_z_us r 2 0 h22)
    (cut0_4_z_7s r 2 h16)
    (cut0_9_z_us r 2 4 h20)
    (cut0_8_z_9s r 2 h12)
    (cut7_2_z_8s r 0 h13)
    (cut7_0_z_us r 0 2 h24)
    (cut7_4_z_us r 0 7 h23)
    (cut7_9_z_us r 0 4 h19)
    (cut7_8_z_9p r 0 h33)
    (cut4_2_7_8s r h7)
    (cut4_0_7_us r 2 h15)
    (cut4_7_z_us r 7 0 h21)
    (cut4_9_7_us r 4 h9)
    (cut4_8_7_9s r h6)
    (cut9_2_z_up r 4 8 h28)
    (cut9_0_z_up r 4 2 h26)
    (cut9_7_z_up r 4 0 h32)
    (cut9_4_z_up r 4 7 h30)
    (cut9_8_z_up r 4 9 h34)
    (cut8_2_9_up r 8 h27)
    (cut8_0_9_up r 2 h25)
    (cut8_7_9_up r 0 h31)
    (cut8_4_9_up r 7 h29)
    (cut8_9_z_up r 9 4 h35)

theorem seed29932 (r : Model) : Yes (asgn r) (seeds 29932) :=
  moveClause r 29932 (sparseMask 0x93016d018f01ab03bd03d1041304d907030781079107b5083d084b087d08b308e308ef09d10af90c4d3089308f3097309d312b312f316b316f317732733275327936ad37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq7298 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6522 r) rfl
  let h18 := neg h (eq6519 r) rfl
  let h19 := neg h (eq6515 r) rfl
  let h20 := neg h (eq6512 r) rfl
  let h21 := neg h (eq1145 r) rfl
  let h22 := neg h (eq1139 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq1088 r) rfl
  let h25 := neg h (eq1063 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq899 r) rfl
  let h30 := neg h (eq622 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq184 r) rfl
  sixTest r.q 2 0 8 3 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_7_us r 2 h19)
    (cut2_8_7_us r 0 h12)
    (cut2_3_7_8s r h7)
    (cut2_6_7_us r 3 h14)
    (cut2_7_z_6s r 7 h15)
    (cut0_2_z_7s r 2 h20)
    (cut0_8_z_us r 2 0 h24)
    (cut0_3_z_8s r 2 h18)
    (cut0_6_z_us r 2 3 h29)
    (cut0_7_z_6s r 2 h16)
    (cut8_2_z_us r 0 7 h31)
    (cut8_0_z_us r 0 2 h33)
    (cut8_3_z_us r 0 8 h30)
    (cut8_6_z_us r 0 3 h27)
    (cut8_7_z_us r 0 6 h25)
    (cut3_2_8_7s r h6)
    (cut3_0_8_us r 2 h17)
    (cut3_8_z_us r 8 0 h23)
    (cut3_6_8_us r 3 h11)
    (cut3_7_8_6s r h8)
    (cut6_2_z_7s r 3 h13)
    (cut6_0_z_us r 3 2 h35)
    (cut6_8_z_us r 3 0 h22)
    (cut6_3_z_8s r 3 h10)
    (cut6_7_z_us r 3 6 h26)
    (cut7_2_z_us r 6 7 h32)
    (cut7_0_z_us r 6 2 h34)
    (cut7_8_z_us r 6 0 h21)
    (cut7_3_z_8s r 6 h9)
    (cut7_6_z_us r 6 3 h28)

theorem seed29933 (r : Model) : Yes (asgn r) (seeds 29933) :=
  moveClause r 29933 (sparseMask 0x9b018f01c003e2052707cb085609050969098509b509cd09d10b630ccb30a130a730cb30cd317d318131e931ed31f932fb32fd37e538bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7562 r) rfl
  let h7 := neg h (eq7561 r) rfl
  let h8 := neg h (eq7454 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6546 r) rfl
  let h17 := neg h (eq6545 r) rfl
  let h18 := neg h (eq6527 r) rfl
  let h19 := neg h (eq6524 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1220 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq999 r) rfl
  let h25 := neg h (eq201 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq1068 r) rfl
  sixTest r.q 2 0 10 4 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_9_us r 2 h18)
    (cut2_10_9_us r 0 h11)
    (cut2_4_9_10s r h7)
    (cut2_7_9_us r 4 h13)
    (cut2_9_z_7s r 9 h14)
    (cut0_2_z_9s r 2 h19)
    (cut0_10_z_us r 2 0 h22)
    (cut0_4_z_10s r 2 h17)
    (cut0_7_z_us r 2 4 h24)
    (cut0_9_z_7s r 2 h15)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_7_z_up r 0 4)
    (cut10_9_z_up r 0 7)
    (cut4_2_10_9s r h6)
    (cut4_0_10_us r 2 h16)
    (cut4_10_z_us r 10 0 h21)
    (cut4_7_10_us r 4 h10)
    (cut4_9_10_7s r h8)
    (cut7_2_z_9s r 4 h12)
    (cut7_0_z_us r 4 2 h25)
    (cut7_10_z_us r 4 0 h20)
    (cut7_4_z_10s r 4 h9)
    (cut7_9_z_us r 4 7 h23)
    (cut9_2_z_up r 7 9 h27)
    (cut9_0_z_up r 7 2 h26)
    (cut9_10_z_up r 7 0)
    (cut9_4_z_10p r 7)
    (cut9_7_z_up r 7 4 h28)

theorem seed29934 (r : Model) : Yes (asgn r) (seeds 29934) :=
  moveClause r 29934 (sparseMask 0x9b01ab01c003d003e2052705d8087d08f60909096e098509b509d009d10b6b0ccb30a130a730cb30cd31b931bd31f131f932ff388d38bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7562 r) rfl
  let h7 := neg h (eq7561 r) rfl
  let h8 := neg h (eq7538 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6524 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1220 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq1257 r) rfl
  sixTest r.q 2 0 10 4 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_0_9_us r 2 h16)
    (cut2_10_9_us r 0 h10)
    (cut2_4_9_10s r h7)
    (cut2_8_9_us r 4 h11)
    (cut2_9_z_8s r 9 h12)
    (cut0_2_z_9s r 2 h17)
    (cut0_10_z_us r 2 0 h19)
    (cut0_4_z_10s r 2 h15)
    (cut0_8_z_us r 2 4 h20)
    (cut0_9_z_8s r 2 h13)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_9_z_up r 0 8)
    (cut4_2_10_9s r h6)
    (cut4_0_10_us r 2 h14)
    (cut4_10_z_us r 10 0 h18)
    (cut4_8_10_us r 4 h9)
    (cut4_9_10_8s r h8)
    (cut8_2_z_9p r 4 h23)
    (cut8_0_z_us r 4 2 h21)
    (cut8_10_z_up r 4 0 h28)
    (cut8_4_z_10p r 4 h25)
    (cut8_9_z_up r 4 8 h27)
    (cut9_2_z_up r 8 9 h24)
    (cut9_0_z_up r 8 2 h22)
    (cut9_10_z_up r 8 0)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h26)

theorem seed29935 (r : Model) : Yes (asgn r) (seeds 29935) :=
  moveClause r 29935 (sparseMask 0x690093016d018f0201029902af03bd0609069b06af07030719076f078107b1083d0a4f0a5f0bc73089308f30df30e730eb30ed30ef31213125316b316f32513253334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 1 0 6 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h9)
    (cut2_0_7_us r 1 h20)
    (cut2_6_7_us r 0 h12)
    (cut2_5_7_6s r h7)
    (cut2_7_z_5s r 7 h15)
    (cut1_2_z_7s r 2 h10)
    (cut1_0_z_us r 2 1 h35)
    (cut1_6_z_us r 2 0 h25)
    (cut1_5_z_6s r 2 h14)
    (cut1_7_z_5s r 2 h16)
    (cut0_2_z_7s r 1 h21)
    (cut0_1_z_us r 1 2 h32)
    (cut0_6_z_us r 1 0 h26)
    (cut0_5_z_6s r 1 h19)
    (cut0_7_z_5s r 1 h17)
    (cut6_2_z_7s r 0 h11)
    (cut6_1_z_us r 0 2 h31)
    (cut6_0_z_us r 0 1 h34)
    (cut6_5_z_us r 0 6 h28)
    (cut6_7_z_us r 0 5 h22)
    (cut5_2_6_7s r h6)
    (cut5_1_6_us r 2 h13)
    (cut5_0_6_us r 1 h18)
    (cut5_6_z_us r 6 0 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_2_z_us r 5 7 h29)
    (cut7_1_z_us r 5 2 h30)
    (cut7_0_z_us r 5 1 h33)
    (cut7_6_z_us r 5 0 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed29936 (r : Model) : Yes (asgn r) (seeds 29936) :=
  moveClause r 29936 (sparseMask 0x69008f016d018f0201029902af03a703bd060f06af06e7078107cb07df082d083d0a4f0a5f0c0b307d308330e130e330e530e930f1312f31613165323d323f3351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6731 r) rfl
  let h11 := neg h (eq6730 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6558 r) rfl
  let h18 := neg h (eq6557 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6509 r) rfl
  let h21 := neg h (eq6506 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1009 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq469 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 1 0 7 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_6_us r 2 h10)
    (cut2_0_6_us r 1 h20)
    (cut2_7_6_us r 0 h14)
    (cut2_5_6_7s r h7)
    (cut2_6_z_5s r 6 h17)
    (cut1_2_z_6s r 2 h11)
    (cut1_0_z_us r 2 1 h35)
    (cut1_7_z_us r 2 0 h24)
    (cut1_5_z_7s r 2 h13)
    (cut1_6_z_5s r 2 h18)
    (cut0_2_z_6s r 1 h21)
    (cut0_1_z_us r 1 2 h32)
    (cut0_7_z_us r 1 0 h25)
    (cut0_5_z_7s r 1 h16)
    (cut0_6_z_5s r 1 h19)
    (cut7_2_z_us r 0 6 h28)
    (cut7_1_z_us r 0 2 h30)
    (cut7_0_z_us r 0 1 h33)
    (cut7_5_z_us r 0 7 h27)
    (cut7_6_z_us r 0 5 h26)
    (cut5_2_7_6s r h6)
    (cut5_1_7_us r 2 h12)
    (cut5_0_7_us r 1 h15)
    (cut5_7_z_us r 7 0 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_2_z_us r 5 6 h29)
    (cut6_1_z_us r 5 2 h31)
    (cut6_0_z_us r 5 1 h34)
    (cut6_7_z_us r 5 0 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed29937 (r : Model) : Yes (asgn r) (seeds 29937) :=
  moveClause r 29937 (sparseMask 0x690093018f01ab020102af02c303bd03d106f3079107b5084b087d088f08e308ef0a4f0a5f0c4d3089308f312b312d312f3133313b317731a731ab3251325333eb33ed37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6601 r) rfl
  let h16 := neg h (eq6597 r) rfl
  let h17 := neg h (eq6595 r) rfl
  let h18 := neg h (eq6594 r) rfl
  let h19 := neg h (eq6593 r) rfl
  let h20 := neg h (eq6515 r) rfl
  let h21 := neg h (eq6512 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1097 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := neg h (eq480 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 2 1 0 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h10)
    (cut2_0_7_us r 1 h20)
    (cut2_8_7_us r 0 h14)
    (cut2_6_7_8s r h7)
    (cut2_7_z_6s r 7 h17)
    (cut1_2_z_7s r 2 h11)
    (cut1_0_z_us r 2 1 h35)
    (cut1_8_z_us r 2 0 h24)
    (cut1_6_z_8s r 2 h13)
    (cut1_7_z_6s r 2 h18)
    (cut0_2_z_7s r 1 h21)
    (cut0_1_z_us r 1 2 h32)
    (cut0_8_z_us r 1 0 h25)
    (cut0_6_z_8s r 1 h16)
    (cut0_7_z_6s r 1 h19)
    (cut8_2_z_us r 0 7 h28)
    (cut8_1_z_us r 0 2 h30)
    (cut8_0_z_us r 0 1 h33)
    (cut8_6_z_us r 0 8 h27)
    (cut8_7_z_us r 0 6 h26)
    (cut6_2_8_7s r h6)
    (cut6_1_8_us r 2 h12)
    (cut6_0_8_us r 1 h15)
    (cut6_8_z_us r 8 0 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_2_z_us r 6 7 h29)
    (cut7_1_z_us r 6 2 h31)
    (cut7_0_z_us r 6 1 h34)
    (cut7_8_z_us r 6 0 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29938 (r : Model) : Yes (asgn r) (seeds 29938) :=
  moveClause r 29938 (sparseMask 0x69009f01ab01c0020102c302d403ce087d088f08f60909096e09810a4f0a5f0c4d30ad30b331b931bb31f531f731f93225329732993855) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq1218 r) rfl
  let h6 := neg h (eq7510 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6694 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6664 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := neg h (eq54 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq488 r) rfl
  let h26 := pos h (eq1148 r) rfl
  let h27 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 0 8 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_10_us r 2 h7)
    (cut2_0_10_us r 1 h15)
    (cut2_8_10_us r 0 h9)
    (cut2_9_10_8s r h6)
    (cut2_10_z_9s r 10 h10)
    (cut1_2_z_10s r 2 h8)
    (cut1_0_z_us r 2 1 h22)
    (cut1_8_z_us r 2 0 h17)
    (cut1_9_z_8s r 2 h13)
    (cut1_10_z_9s r 2 h11)
    (cut0_2_z_10s r 1 h16)
    (cut0_1_z_us r 1 2 h20)
    (cut0_8_z_us r 1 0 h18)
    (cut0_9_z_8s r 1 h14)
    (cut0_10_z_9s r 1 h12)
    (cut8_2_z_10p r 0 h25)
    (cut8_1_z_us r 0 2 h19)
    (cut8_0_z_us r 0 1 h21)
    (cut8_9_z_up r 0 8 h27)
    (cut8_10_z_9p r 0)
    (cut9_2_z_10p r 8)
    (cut9_1_z_up r 8 2 h24)
    (cut9_0_z_up r 8 1 h23)
    (cut9_8_z_up r 8 0 h26)
    (cut9_10_z_up r 8 9)
    (cut10_2_z_up r 9 10)
    (cut10_1_z_up r 9 2)
    (cut10_0_z_up r 9 1)
    (cut10_8_z_up r 9 0)
    (cut10_9_z_up r 9 8)

theorem seed29939 (r : Model) : Yes (asgn r) (seeds 29939) :=
  moveClause r 29939 (sparseMask 0x69009f01aa01c0020102c202d4087308f609130921096e097d0a4f0a5f0c8d30ad30b331b731c131c331c531ef32293297329938c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6668 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6533 r) rfl
  let h16 := neg h (eq6530 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq258 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 0 9 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_10_us r 2 h7)
    (cut2_0_10_us r 1 h15)
    (cut2_9_10_us r 0 h9)
    (cut2_8_10_9s r h6)
    (cut2_10_z_8s r 10 h11)
    (cut1_2_z_10s r 2 h8)
    (cut1_0_z_us r 2 1 h20)
    (cut1_9_z_us r 2 0 h17)
    (cut1_8_z_9s r 2 h10)
    (cut1_10_z_8s r 2 h12)
    (cut0_2_z_10s r 1 h16)
    (cut0_1_z_us r 1 2 h19)
    (cut0_9_z_us r 1 0 h18)
    (cut0_8_z_9s r 1 h14)
    (cut0_10_z_8s r 1 h13)
    (cut9_2_z_10p r 0)
    (cut9_1_z_up r 0 2 h24)
    (cut9_0_z_up r 0 1 h22)
    (cut9_8_z_up r 0 9 h25)
    (cut9_10_z_up r 0 8)
    (cut8_2_9_10p r )
    (cut8_1_9_up r 2 h23)
    (cut8_0_9_up r 1 h21)
    (cut8_9_z_up r 9 0 h26)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_1_z_up r 8 2)
    (cut10_0_z_up r 8 1)
    (cut10_9_z_up r 8 0)
    (cut10_8_z_up r 8 9)

theorem seed29940 (r : Model) : Yes (asgn r) (seeds 29940) :=
  moveClause r 29940 (sparseMask 0x69009b01c0020102d403b803e207c7090509660985099109cd0a4f0a5f0ccb30a130a7317d317f31813185318d31f9321b321f327f328138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7567 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6634 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6524 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq54 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq363 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 1 0 10 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_9_us r 2 h7)
    (cut2_0_9_us r 1 h17)
    (cut2_10_9_us r 0 h11)
    (cut2_7_9_10s r h6)
    (cut2_9_z_7s r 9 h14)
    (cut1_2_z_9s r 2 h8)
    (cut1_0_z_us r 2 1 h23)
    (cut1_10_z_us r 2 0 h20)
    (cut1_7_z_10s r 2 h10)
    (cut1_9_z_7s r 2 h15)
    (cut0_2_z_9s r 1 h18)
    (cut0_1_z_us r 1 2 h22)
    (cut0_10_z_us r 1 0 h21)
    (cut0_7_z_10s r 1 h13)
    (cut0_9_z_7s r 1 h16)
    (cut10_2_z_up r 0 9)
    (cut10_1_z_up r 0 2)
    (cut10_0_z_up r 0 1)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut7_2_10_9p r h26)
    (cut7_1_10_us r 2 h9)
    (cut7_0_10_us r 1 h12)
    (cut7_10_z_us r 10 0 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_2_z_up r 7 9 h27)
    (cut9_1_z_up r 7 2 h25)
    (cut9_0_z_up r 7 1 h24)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)

theorem seed29941 (r : Model) : Yes (asgn r) (seeds 29941) :=
  moveClause r 29941 (sparseMask 0x8b024502af02d403bd03e2043f04c504ea061b06d007df080708560905096909f90a5f0b0330d130d530ef317f31d731d931db31dd322b322d326332873289335b337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7131 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6722 r) rfl
  let h14 := neg h (eq6721 r) rfl
  let h15 := neg h (eq6682 r) rfl
  let h16 := neg h (eq6681 r) rfl
  let h17 := neg h (eq6680 r) rfl
  let h18 := neg h (eq6679 r) rfl
  let h19 := neg h (eq6635 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq545 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq292 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 1 3 7 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h13)
    (cut2_3_5_us r 1 h22)
    (cut2_7_5_us r 3 h20)
    (cut2_9_5_7s r h6)
    (cut2_5_z_9s r 5 h17)
    (cut1_2_z_5s r 2 h14)
    (cut1_3_z_us r 2 1 h27)
    (cut1_7_z_us r 2 3 h25)
    (cut1_9_z_7s r 2 h19)
    (cut1_5_z_9s r 2 h18)
    (cut3_2_z_5s r 1 h21)
    (cut3_1_z_us r 1 2 h30)
    (cut3_7_z_us r 1 3 h24)
    (cut3_9_z_7s r 1 h12)
    (cut3_5_z_9s r 1 h11)
    (cut7_2_z_us r 3 5 h28)
    (cut7_1_z_us r 3 2 h29)
    (cut7_3_z_us r 3 1 h26)
    (cut7_9_z_us r 3 7 h23)
    (cut7_5_z_9s r 3 h7)
    (cut9_2_z_up r 7 5 h32)
    (cut9_1_z_up r 7 2 h31)
    (cut9_3_z_up r 7 1 h33)
    (cut9_7_z_up r 7 3 h35)
    (cut9_5_z_up r 7 9 h34)
    (cut5_2_9_us r 5 h15)
    (cut5_1_9_us r 2 h16)
    (cut5_3_9_us r 1 h10)
    (cut5_7_9_us r 3 h8)
    (cut5_9_z_7s r 9 h9)

theorem seed29942 (r : Model) : Yes (asgn r) (seeds 29942) :=
  moveClause r 29942 (sparseMask 0x8b024502af03bd043f04c5062107df0807097909cd09f90a5f0b0330d130d530ef3189320b320d320f3211322b322d3265329f32a1335f339133933561) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6722 r) rfl
  let h14 := neg h (eq6721 r) rfl
  let h15 := neg h (eq6708 r) rfl
  let h16 := neg h (eq6707 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6705 r) rfl
  let h19 := neg h (eq6640 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq545 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq292 r) rfl
  sixTest r.q 2 1 3 7 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h13)
    (cut2_3_5_us r 1 h22)
    (cut2_7_5_us r 3 h20)
    (cut2_10_5_7s r h6)
    (cut2_5_z_10s r 5 h17)
    (cut1_2_z_5s r 2 h14)
    (cut1_3_z_us r 2 1 h27)
    (cut1_7_z_us r 2 3 h25)
    (cut1_10_z_7s r 2 h19)
    (cut1_5_z_10s r 2 h18)
    (cut3_2_z_5s r 1 h21)
    (cut3_1_z_us r 1 2 h30)
    (cut3_7_z_us r 1 3 h24)
    (cut3_10_z_7s r 1 h12)
    (cut3_5_z_10s r 1 h11)
    (cut7_2_z_us r 3 5 h28)
    (cut7_1_z_us r 3 2 h29)
    (cut7_3_z_us r 3 1 h26)
    (cut7_10_z_us r 3 7 h23)
    (cut7_5_z_10s r 3 h7)
    (cut10_2_z_up r 7 5)
    (cut10_1_z_up r 7 2)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut5_2_10_us r 5 h15)
    (cut5_1_10_us r 2 h16)
    (cut5_3_10_us r 1 h10)
    (cut5_7_10_us r 3 h8)
    (cut5_10_z_7s r 10 h9)

theorem seed29943 (r : Model) : Yes (asgn r) (seeds 29943) :=
  moveClause r 29943 (sparseMask 0x8b024502c302d403d103e2043f04d904ea061b06c006d0088f08b308f60909096e09f90a5f0b0b30d130d530f931bb31d731d931db31dd322b322d327b32873289336f3383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7139 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6722 r) rfl
  let h13 := neg h (eq6721 r) rfl
  let h14 := neg h (eq6682 r) rfl
  let h15 := neg h (eq6681 r) rfl
  let h16 := neg h (eq6680 r) rfl
  let h17 := neg h (eq6679 r) rfl
  let h18 := neg h (eq6665 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq545 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq292 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 3 8 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h12)
    (cut2_3_5_us r 1 h21)
    (cut2_8_5_us r 3 h19)
    (cut2_9_5_8s r h6)
    (cut2_5_z_9s r 5 h16)
    (cut1_2_z_5s r 2 h13)
    (cut1_3_z_us r 2 1 h25)
    (cut1_8_z_us r 2 3 h23)
    (cut1_9_z_8s r 2 h18)
    (cut1_5_z_9s r 2 h17)
    (cut3_2_z_5s r 1 h20)
    (cut3_1_z_us r 1 2 h28)
    (cut3_8_z_us r 1 3 h22)
    (cut3_9_z_8s r 1 h11)
    (cut3_5_z_9s r 1 h10)
    (cut8_2_z_us r 3 5 h26)
    (cut8_1_z_us r 3 2 h27)
    (cut8_3_z_us r 3 1 h24)
    (cut8_9_z_up r 3 8 h35)
    (cut8_5_z_9p r 3 h32)
    (cut9_2_z_up r 8 5 h30)
    (cut9_1_z_up r 8 2 h29)
    (cut9_3_z_up r 8 1 h31)
    (cut9_8_z_up r 8 3 h34)
    (cut9_5_z_up r 8 9 h33)
    (cut5_2_9_us r 5 h14)
    (cut5_1_9_us r 2 h15)
    (cut5_3_9_us r 1 h9)
    (cut5_8_9_us r 3 h7)
    (cut5_9_z_8s r 9 h8)

theorem seed29944 (r : Model) : Yes (asgn r) (seeds 29944) :=
  moveClause r 29944 (sparseMask 0x8b024502c303d1043f04d9062106be088f08b3097d09d009f90a5f0b0b30d130d530f931c3320b320d320f3211322b322d327d329f32a1337333973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7140 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq6722 r) rfl
  let h13 := neg h (eq6721 r) rfl
  let h14 := neg h (eq6708 r) rfl
  let h15 := neg h (eq6707 r) rfl
  let h16 := neg h (eq6706 r) rfl
  let h17 := neg h (eq6705 r) rfl
  let h18 := neg h (eq6669 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1115 r) rfl
  let h23 := neg h (eq1097 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq545 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq292 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 3 8 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h12)
    (cut2_3_5_us r 1 h21)
    (cut2_8_5_us r 3 h19)
    (cut2_10_5_8s r h6)
    (cut2_5_z_10s r 5 h16)
    (cut1_2_z_5s r 2 h13)
    (cut1_3_z_us r 2 1 h25)
    (cut1_8_z_us r 2 3 h23)
    (cut1_10_z_8s r 2 h18)
    (cut1_5_z_10s r 2 h17)
    (cut3_2_z_5s r 1 h20)
    (cut3_1_z_us r 1 2 h28)
    (cut3_8_z_us r 1 3 h22)
    (cut3_10_z_8s r 1 h11)
    (cut3_5_z_10s r 1 h10)
    (cut8_2_z_us r 3 5 h26)
    (cut8_1_z_us r 3 2 h27)
    (cut8_3_z_us r 3 1 h24)
    (cut8_10_z_up r 3 8 h30)
    (cut8_5_z_10p r 3 h29)
    (cut10_2_z_up r 8 5)
    (cut10_1_z_up r 8 2)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut5_2_10_us r 5 h14)
    (cut5_1_10_us r 2 h15)
    (cut5_3_10_us r 1 h9)
    (cut5_8_10_us r 3 h7)
    (cut5_10_z_8s r 10 h8)

theorem seed29945 (r : Model) : Yes (asgn r) (seeds 29945) :=
  moveClause r 29945 (sparseMask 0x97024502c303d1043f04d9062106be0865099109a909bf09d009f90a5f0b1530f730f93191319531c5320b320f323732673269329f32a13397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6752 r) rfl
  let h12 := neg h (eq6751 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6707 r) rfl
  let h15 := neg h (eq6705 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq6646 r) rfl
  let h18 := neg h (eq6644 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6567 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq545 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq292 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 3 10 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_8_us r 2 h11)
    (cut2_3_8_us r 1 h18)
    (cut2_10_8_us r 3 h16)
    (cut2_5_8_10s r h7)
    (cut2_8_z_5s r 8 h19)
    (cut1_2_z_8s r 2 h12)
    (cut1_3_z_us r 2 1 h25)
    (cut1_10_z_us r 2 3 h23)
    (cut1_5_z_10s r 2 h15)
    (cut1_8_z_5s r 2 h20)
    (cut3_2_z_8s r 1 h17)
    (cut3_1_z_us r 1 2 h28)
    (cut3_10_z_us r 1 3 h22)
    (cut3_5_z_10s r 1 h10)
    (cut3_8_z_5s r 1 h13)
    (cut10_2_z_up r 3 8)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_2_10_8s r h6)
    (cut5_1_10_us r 2 h14)
    (cut5_3_10_us r 1 h9)
    (cut5_10_z_us r 10 3 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_2_z_us r 5 8 h26)
    (cut8_1_z_us r 5 2 h27)
    (cut8_3_z_us r 5 1 h24)
    (cut8_10_z_up r 5 3 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29946 (r : Model) : Yes (asgn r) (seeds 29946) :=
  moveClause r 29946 (sparseMask 0x93024502af03bd043f04c506ff07b5099109a909c709cd09f90a5f0b15312d312f31533157318b3213321732493251325332a332a534073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7410 r) rfl
  let h7 := neg h (eq7409 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6711 r) rfl
  let h16 := neg h (eq6709 r) rfl
  let h17 := neg h (eq6641 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6594 r) rfl
  let h22 := neg h (eq1256 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1238 r) rfl
  let h25 := neg h (eq1226 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq545 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq292 r) rfl
  sixTest r.q 2 1 3 10 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h12)
    (cut2_3_7_us r 1 h19)
    (cut2_10_7_us r 3 h17)
    (cut2_6_7_10s r h7)
    (cut2_7_z_6s r 7 h20)
    (cut1_2_z_7s r 2 h13)
    (cut1_3_z_us r 2 1 h27)
    (cut1_10_z_us r 2 3 h25)
    (cut1_6_z_10s r 2 h16)
    (cut1_7_z_6s r 2 h21)
    (cut3_2_z_7s r 1 h18)
    (cut3_1_z_us r 1 2 h30)
    (cut3_10_z_us r 1 3 h24)
    (cut3_6_z_10s r 1 h11)
    (cut3_7_z_6s r 1 h14)
    (cut10_2_z_up r 3 7)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut10_7_z_up r 3 6)
    (cut6_2_10_7s r h6)
    (cut6_1_10_us r 2 h15)
    (cut6_3_10_us r 1 h10)
    (cut6_10_z_us r 10 3 h23)
    (cut6_7_10_us r 6 h9)
    (cut7_2_z_us r 6 7 h28)
    (cut7_1_z_us r 6 2 h29)
    (cut7_3_z_us r 6 1 h26)
    (cut7_10_z_us r 6 3 h22)
    (cut7_6_z_10s r 6 h8)

theorem seed29947 (r : Model) : Yes (asgn r) (seeds 29947) :=
  moveClause r 29947 (sparseMask 0x8b0267029903a7054705b106210719075b097509c70a0d0a5f0b5930d930dd30e5314b320b320d320f3211322b322d32c332f332f5334d338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6722 r) rfl
  let h14 := neg h (eq6721 r) rfl
  let h15 := neg h (eq6708 r) rfl
  let h16 := neg h (eq6707 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6705 r) rfl
  let h19 := neg h (eq6609 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq677 r) rfl
  let h28 := neg h (eq469 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq309 r) rfl
  sixTest r.q 2 1 4 6 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h13)
    (cut2_4_5_us r 1 h22)
    (cut2_6_5_us r 4 h20)
    (cut2_10_5_6s r h6)
    (cut2_5_z_10s r 5 h17)
    (cut1_2_z_5s r 2 h14)
    (cut1_4_z_us r 2 1 h27)
    (cut1_6_z_us r 2 4 h25)
    (cut1_10_z_6s r 2 h19)
    (cut1_5_z_10s r 2 h18)
    (cut4_2_z_5s r 1 h21)
    (cut4_1_z_us r 1 2 h30)
    (cut4_6_z_us r 1 4 h24)
    (cut4_10_z_6s r 1 h12)
    (cut4_5_z_10s r 1 h11)
    (cut6_2_z_us r 4 5 h28)
    (cut6_1_z_us r 4 2 h29)
    (cut6_4_z_us r 4 1 h26)
    (cut6_10_z_us r 4 6 h23)
    (cut6_5_z_10s r 4 h7)
    (cut10_2_z_up r 6 5)
    (cut10_1_z_up r 6 2)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)
    (cut10_5_z_up r 6 10)
    (cut5_2_10_us r 5 h15)
    (cut5_1_10_us r 2 h16)
    (cut5_4_10_us r 1 h10)
    (cut5_6_10_us r 4 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed29948 (r : Model) : Yes (asgn r) (seeds 29948) :=
  moveClause r 29948 (sparseMask 0x8f026702af03bd054705c706ff07df081b097909cd0a0d0a5f0b63311b311f312f31893213321532173219323d323f32d132f732f933e734073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6731 r) rfl
  let h14 := neg h (eq6730 r) rfl
  let h15 := neg h (eq6712 r) rfl
  let h16 := neg h (eq6711 r) rfl
  let h17 := neg h (eq6710 r) rfl
  let h18 := neg h (eq6709 r) rfl
  let h19 := neg h (eq6640 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6587 r) rfl
  let h22 := neg h (eq6585 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq677 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq309 r) rfl
  sixTest r.q 2 1 4 7 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_6_us r 2 h13)
    (cut2_4_6_us r 1 h22)
    (cut2_7_6_us r 4 h20)
    (cut2_10_6_7s r h6)
    (cut2_6_z_10s r 6 h17)
    (cut1_2_z_6s r 2 h14)
    (cut1_4_z_us r 2 1 h27)
    (cut1_7_z_us r 2 4 h25)
    (cut1_10_z_7s r 2 h19)
    (cut1_6_z_10s r 2 h18)
    (cut4_2_z_6s r 1 h21)
    (cut4_1_z_us r 1 2 h30)
    (cut4_7_z_us r 1 4 h24)
    (cut4_10_z_7s r 1 h12)
    (cut4_6_z_10s r 1 h11)
    (cut7_2_z_us r 4 6 h28)
    (cut7_1_z_us r 4 2 h29)
    (cut7_4_z_us r 4 1 h26)
    (cut7_10_z_us r 4 7 h23)
    (cut7_6_z_10s r 4 h7)
    (cut10_2_z_up r 7 6)
    (cut10_1_z_up r 7 2)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_us r 6 h15)
    (cut6_1_10_us r 2 h16)
    (cut6_4_10_us r 1 h10)
    (cut6_7_10_us r 4 h8)
    (cut6_10_z_7s r 10 h9)

theorem seed29949 (r : Model) : Yes (asgn r) (seeds 29949) :=
  moveClause r 29949 (sparseMask 0x93026702af02c303bd03d1054705c705db06f3079107b5084b088f08c508e308ef0a0d0a5f0b6b312d312f315b315f317731a731ab3251325332bd32d732d933eb33ed37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq988 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6741 r) rfl
  let h14 := neg h (eq6740 r) rfl
  let h15 := neg h (eq6657 r) rfl
  let h16 := neg h (eq6655 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6594 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1139 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1097 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq677 r) rfl
  let h31 := neg h (eq490 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq355 r) rfl
  let h34 := neg h (eq345 r) rfl
  let h35 := neg h (eq309 r) rfl
  sixTest r.q 2 1 4 8 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h13)
    (cut2_4_7_us r 1 h19)
    (cut2_8_7_us r 4 h17)
    (cut2_6_7_8s r h7)
    (cut2_7_z_6s r 7 h20)
    (cut1_2_z_7s r 2 h14)
    (cut1_4_z_us r 2 1 h30)
    (cut1_8_z_us r 2 4 h25)
    (cut1_6_z_8s r 2 h16)
    (cut1_7_z_6s r 2 h21)
    (cut4_2_z_7s r 1 h18)
    (cut4_1_z_us r 1 2 h35)
    (cut4_8_z_us r 1 4 h24)
    (cut4_6_z_8s r 1 h11)
    (cut4_7_z_6s r 1 h12)
    (cut8_2_z_us r 4 7 h31)
    (cut8_1_z_us r 4 2 h33)
    (cut8_4_z_us r 4 1 h28)
    (cut8_6_z_us r 4 8 h27)
    (cut8_7_z_us r 4 6 h26)
    (cut6_2_8_7s r h6)
    (cut6_1_8_us r 2 h15)
    (cut6_4_8_us r 1 h10)
    (cut6_8_z_us r 8 4 h23)
    (cut6_7_8_us r 6 h9)
    (cut7_2_z_us r 6 7 h32)
    (cut7_1_z_us r 6 2 h34)
    (cut7_4_z_us r 6 1 h29)
    (cut7_8_z_us r 6 4 h22)
    (cut7_6_z_8s r 6 h8)

theorem seed29950 (r : Model) : Yes (asgn r) (seeds 29950) :=
  moveClause r 29950 (sparseMask 0x93026702c303d1054705db07c70848088f08c508ec097d09cc09d00a0d0a5f0b6b315b315f317731c3321b321d321f32213251325332e132fb32fd3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1097 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq677 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq309 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 4 8 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_7_us r 2 h10)
    (cut2_4_7_us r 1 h19)
    (cut2_8_7_us r 4 h17)
    (cut2_10_7_8s r h6)
    (cut2_7_z_10s r 7 h14)
    (cut1_2_z_7s r 2 h11)
    (cut1_4_z_us r 2 1 h23)
    (cut1_8_z_us r 2 4 h21)
    (cut1_10_z_8s r 2 h16)
    (cut1_7_z_10s r 2 h15)
    (cut4_2_z_7s r 1 h18)
    (cut4_1_z_us r 1 2 h26)
    (cut4_8_z_us r 1 4 h20)
    (cut4_10_z_8s r 1 h9)
    (cut4_7_z_10s r 1 h8)
    (cut8_2_z_us r 4 7 h24)
    (cut8_1_z_us r 4 2 h25)
    (cut8_4_z_us r 4 1 h22)
    (cut8_10_z_up r 4 8 h30)
    (cut8_7_z_10p r 4 h27)
    (cut10_2_z_up r 8 7)
    (cut10_1_z_up r 8 2)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h12)
    (cut7_1_10_us r 2 h13)
    (cut7_4_10_us r 1 h7)
    (cut7_8_10_up r 4 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed29951 (r : Model) : Yes (asgn r) (seeds 29951) :=
  moveClause r 29951 (sparseMask 0x93026702af02d403bd03e2054705c705ec061b06d007b108560921094b095709690a0d0a5f0b7130ed30ef315b315f318131d731db3251325332b132e332e5337d337f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6741 r) rfl
  let h14 := neg h (eq6740 r) rfl
  let h15 := neg h (eq6681 r) rfl
  let h16 := neg h (eq6679 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6562 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1197 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq677 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq309 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 1 4 9 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h13)
    (cut2_4_7_us r 1 h19)
    (cut2_9_7_us r 4 h17)
    (cut2_5_7_9s r h7)
    (cut2_7_z_5s r 7 h20)
    (cut1_2_z_7s r 2 h14)
    (cut1_4_z_us r 2 1 h27)
    (cut1_9_z_us r 2 4 h25)
    (cut1_5_z_9s r 2 h16)
    (cut1_7_z_5s r 2 h21)
    (cut4_2_z_7s r 1 h18)
    (cut4_1_z_us r 1 2 h30)
    (cut4_9_z_us r 1 4 h24)
    (cut4_5_z_9s r 1 h11)
    (cut4_7_z_5s r 1 h12)
    (cut9_2_z_up r 4 7 h32)
    (cut9_1_z_up r 4 2 h31)
    (cut9_4_z_up r 4 1 h33)
    (cut9_5_z_up r 4 9 h34)
    (cut9_7_z_up r 4 5 h35)
    (cut5_2_9_7s r h6)
    (cut5_1_9_us r 2 h15)
    (cut5_4_9_us r 1 h10)
    (cut5_9_z_us r 9 4 h23)
    (cut5_7_9_us r 5 h9)
    (cut7_2_z_us r 5 7 h28)
    (cut7_1_z_us r 5 2 h29)
    (cut7_4_z_us r 5 1 h26)
    (cut7_9_z_us r 5 4 h22)
    (cut7_5_z_9s r 5 h8)

theorem seed29952 (r : Model) : Yes (asgn r) (seeds 29952) :=
  moveClause r 29952 (sparseMask 0x9f026702c202d4054705da05ec087308f60921094b096e097d0a0d0a5f0b7131c331c531ef3205320932293297329932e132ef38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6776 r) rfl
  let h10 := neg h (eq6775 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6670 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 4 9 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_10_us r 2 h9)
    (cut2_4_10_us r 1 h13)
    (cut2_9_10_us r 4 h11)
    (cut2_8_10_9s r h6)
    (cut2_10_z_8s r 10 h15)
    (cut1_2_z_10s r 2 h10)
    (cut1_4_z_us r 2 1 h19)
    (cut1_9_z_us r 2 4 h18)
    (cut1_8_z_9s r 2 h14)
    (cut1_10_z_8s r 2 h16)
    (cut4_2_z_10s r 1 h12)
    (cut4_1_z_us r 1 2 h20)
    (cut4_9_z_us r 1 4 h17)
    (cut4_8_z_9s r 1 h7)
    (cut4_10_z_8s r 1 h8)
    (cut9_2_z_10p r 4)
    (cut9_1_z_up r 4 2 h22)
    (cut9_4_z_up r 4 1 h24)
    (cut9_8_z_up r 4 9 h25)
    (cut9_10_z_up r 4 8)
    (cut8_2_9_10p r )
    (cut8_1_9_up r 2 h21)
    (cut8_4_9_up r 1 h23)
    (cut8_9_z_up r 9 4 h26)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_1_z_up r 8 2)
    (cut10_4_z_up r 8 1)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed29953 (r : Model) : Yes (asgn r) (seeds 29953) :=
  moveClause r 29953 (sparseMask 0x9b026702c002d403e2054705d805ec08790909099109b509d00a0d0a5f0b7531bb31bd31d131d531f93223327f328132df32ff38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq1158 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6764 r) rfl
  let h10 := neg h (eq6763 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6666 r) rfl
  let h16 := neg h (eq6665 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq749 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 4 10 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_9_us r 2 h9)
    (cut2_4_9_us r 1 h14)
    (cut2_10_9_us r 4 h12)
    (cut2_8_9_10s r h6)
    (cut2_9_z_8s r 9 h15)
    (cut1_2_z_9s r 2 h10)
    (cut1_4_z_us r 2 1 h19)
    (cut1_10_z_us r 2 4 h18)
    (cut1_8_z_10s r 2 h11)
    (cut1_9_z_8s r 2 h16)
    (cut4_2_z_9s r 1 h13)
    (cut4_1_z_us r 1 2 h20)
    (cut4_10_z_us r 1 4 h17)
    (cut4_8_z_10s r 1 h7)
    (cut4_9_z_8s r 1 h8)
    (cut10_2_z_up r 4 9)
    (cut10_1_z_up r 4 2)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_2_10_9p r )
    (cut8_1_10_up r 2 h21)
    (cut8_4_10_up r 1 h24)
    (cut8_10_z_up r 10 4 h26)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h23)
    (cut9_1_z_up r 8 2 h22)
    (cut9_4_z_up r 8 1 h25)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed29954 (r : Model) : Yes (asgn r) (seeds 29954) :=
  moveClause r 29954 (sparseMask 0x93028104010497063d066d07c7099109bf09cd0a1d0a5f0b1530cf30d331633167318b321b321d321f3221323b3251325332a9339133933553355535c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7126 r) rfl
  let h8 := neg h (eq7125 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq6716 r) rfl
  let h16 := neg h (eq6715 r) rfl
  let h17 := neg h (eq6714 r) rfl
  let h18 := neg h (eq6713 r) rfl
  let h19 := neg h (eq6641 r) rfl
  let h20 := neg h (eq6623 r) rfl
  let h21 := neg h (eq6621 r) rfl
  let h22 := neg h (eq6549 r) rfl
  let h23 := neg h (eq6547 r) rfl
  let h24 := neg h (eq1256 r) rfl
  let h25 := neg h (eq1249 r) rfl
  let h26 := neg h (eq1226 r) rfl
  let h27 := neg h (eq824 r) rfl
  let h28 := neg h (eq800 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 2 1 5 3 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_7_us r 2 h12)
    (cut2_5_7_us r 1 h21)
    (cut2_3_7_5s r h8)
    (cut2_10_7_us r 3 h19)
    (cut2_7_z_10s r 7 h17)
    (cut1_2_z_7s r 2 h13)
    (cut1_5_z_us r 2 1 h28)
    (cut1_3_z_5s r 2 h23)
    (cut1_10_z_us r 2 3 h26)
    (cut1_7_z_10s r 2 h18)
    (cut5_2_z_7s r 1 h20)
    (cut5_1_z_us r 1 2 h30)
    (cut5_3_z_us r 1 5 h29)
    (cut5_10_z_us r 1 3 h25)
    (cut5_7_z_10s r 1 h10)
    (cut3_2_5_7s r h7)
    (cut3_1_5_us r 2 h22)
    (cut3_5_z_us r 5 1 h27)
    (cut3_10_5_us r 3 h14)
    (cut3_7_5_10s r h6)
    (cut10_2_z_up r 3 7)
    (cut10_1_z_up r 3 2)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h15)
    (cut7_1_10_us r 2 h16)
    (cut7_5_10_us r 1 h9)
    (cut7_3_10_us r 5 h11)
    (cut7_10_z_us r 10 3 h24)

theorem seed29955 (r : Model) : Yes (asgn r) (seeds 29955) :=
  moveClause r 29955 (sparseMask 0x97028102c003ce0401049704d6063d066d06be0879099109bf09d00a1d0a5f0b1530cf30d331a131a531c532233225323b3267326933973563356535cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6718 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq6670 r) rfl
  let h16 := neg h (eq6654 r) rfl
  let h17 := neg h (eq6652 r) rfl
  let h18 := neg h (eq6549 r) rfl
  let h19 := neg h (eq6547 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq824 r) rfl
  let h23 := neg h (eq800 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq322 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 5 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_8_us r 2 h10)
    (cut2_5_8_us r 1 h17)
    (cut2_3_8_5s r h8)
    (cut2_10_8_us r 3 h15)
    (cut2_8_z_10s r 8 h13)
    (cut1_2_z_8s r 2 h11)
    (cut1_5_z_us r 2 1 h23)
    (cut1_3_z_5s r 2 h19)
    (cut1_10_z_us r 2 3 h21)
    (cut1_8_z_10s r 2 h14)
    (cut5_2_z_8s r 1 h16)
    (cut5_1_z_us r 1 2 h25)
    (cut5_3_z_us r 1 5 h24)
    (cut5_10_z_us r 1 3 h20)
    (cut5_8_z_10s r 1 h9)
    (cut3_2_5_8s r h7)
    (cut3_1_5_us r 2 h18)
    (cut3_5_z_us r 5 1 h22)
    (cut3_10_5_us r 3 h12)
    (cut3_8_5_10s r h6)
    (cut10_2_z_up r 3 8)
    (cut10_1_z_up r 3 2)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h27)
    (cut8_1_10_up r 2 h26)
    (cut8_5_10_up r 1 h29)
    (cut8_3_10_up r 5 h28)
    (cut8_10_z_up r 10 3 h30)

theorem seed29956 (r : Model) : Yes (asgn r) (seeds 29956) :=
  moveClause r 29956 (sparseMask 0x9702c002d403ce03e2041904ea08790921093d099109d00a490a5f0b1531bd31c531c731cb32233225326732693295382f383138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7492 r) rfl
  let h8 := neg h (eq7491 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6718 r) rfl
  let h13 := neg h (eq6717 r) rfl
  let h14 := neg h (eq6673 r) rfl
  let h15 := neg h (eq6671 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq6666 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq1184 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq353 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 9 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_8_us r 2 h10)
    (cut2_9_8_us r 1 h17)
    (cut2_3_8_9s r h8)
    (cut2_10_8_us r 3 h16)
    (cut2_8_z_10s r 8 h12)
    (cut1_2_z_8s r 2 h11)
    (cut1_9_z_us r 2 1 h20)
    (cut1_3_z_9s r 2 h15)
    (cut1_10_z_us r 2 3 h18)
    (cut1_8_z_10s r 2 h13)
    (cut9_2_z_up r 1 8 h24)
    (cut9_1_z_up r 1 2 h22)
    (cut9_3_z_up r 1 9 h25)
    (cut9_10_z_up r 1 3)
    (cut9_8_z_10p r 1)
    (cut3_2_9_8s r h7)
    (cut3_1_9_us r 2 h14)
    (cut3_9_z_us r 9 1 h19)
    (cut3_10_9_us r 3 h9)
    (cut3_8_9_10s r h6)
    (cut10_2_z_up r 3 8)
    (cut10_1_z_up r 3 2)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h23)
    (cut8_1_10_up r 2 h21)
    (cut8_9_10_up r 1)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h26)

theorem seed29957 (r : Model) : Yes (asgn r) (seeds 29957) :=
  moveClause r 29957 (sparseMask 0x8f02d403e2052105ec06ff0921094b099109c70a490a5f0b753143314d31cf31d33213321532173219323d323f32f134113677367938df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7272 r) rfl
  let h9 := neg h (eq7271 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6731 r) rfl
  let h13 := neg h (eq6730 r) rfl
  let h14 := neg h (eq6712 r) rfl
  let h15 := neg h (eq6711 r) rfl
  let h16 := neg h (eq6710 r) rfl
  let h17 := neg h (eq6709 r) rfl
  let h18 := neg h (eq6677 r) rfl
  let h19 := neg h (eq6675 r) rfl
  let h20 := neg h (eq6610 r) rfl
  let h21 := neg h (eq6605 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 2 1 9 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_6_us r 2 h12)
    (cut2_9_6_us r 1 h21)
    (cut2_4_6_9s r h9)
    (cut2_10_6_us r 4 h20)
    (cut2_6_z_10s r 6 h16)
    (cut1_2_z_6s r 2 h13)
    (cut1_9_z_us r 2 1 h25)
    (cut1_4_z_9s r 2 h19)
    (cut1_10_z_us r 2 4 h23)
    (cut1_6_z_10s r 2 h17)
    (cut9_2_z_up r 1 6 h27)
    (cut9_1_z_up r 1 2 h26)
    (cut9_4_z_up r 1 9 h28)
    (cut9_10_z_up r 1 4)
    (cut9_6_z_10p r 1)
    (cut4_2_9_6s r h8)
    (cut4_1_9_us r 2 h18)
    (cut4_9_z_us r 9 1 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_6_9_10s r h7)
    (cut10_2_z_up r 4 6)
    (cut10_1_z_up r 4 2)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h14)
    (cut6_1_10_us r 2 h15)
    (cut6_9_10_us r 1 h10)
    (cut6_4_10_9s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed29958 (r : Model) : Yes (asgn r) (seeds 29958) :=
  moveClause r 29958 (sparseMask 0x9302d403e2052105c205ec07c70921094b0966099109cd0a490a5f0b753181318b31cf31d3321b321d321f32213251325332f1376f377138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7396 r) rfl
  let h8 := neg h (eq7395 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6677 r) rfl
  let h17 := neg h (eq6675 r) rfl
  let h18 := neg h (eq6641 r) rfl
  let h19 := neg h (eq6636 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1170 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 1 9 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_7_us r 2 h10)
    (cut2_9_7_us r 1 h19)
    (cut2_4_7_9s r h8)
    (cut2_10_7_us r 4 h18)
    (cut2_7_z_10s r 7 h14)
    (cut1_2_z_7s r 2 h11)
    (cut1_9_z_us r 2 1 h23)
    (cut1_4_z_9s r 2 h17)
    (cut1_10_z_us r 2 4 h21)
    (cut1_7_z_10s r 2 h15)
    (cut9_2_z_up r 1 7 h25)
    (cut9_1_z_up r 1 2 h24)
    (cut9_4_z_up r 1 9 h27)
    (cut9_10_z_up r 1 4)
    (cut9_7_z_10p r 1)
    (cut4_2_9_7s r h7)
    (cut4_1_9_us r 2 h16)
    (cut4_9_z_us r 9 1 h22)
    (cut4_10_9_us r 4 h9)
    (cut4_7_9_10s r h6)
    (cut10_2_z_up r 4 7)
    (cut10_1_z_up r 4 2)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h12)
    (cut7_1_10_us r 2 h13)
    (cut7_9_10_up r 1 h28)
    (cut7_4_10_9p r h26)
    (cut7_10_z_us r 10 4 h20)

theorem seed29959 (r : Model) : Yes (asgn r) (seeds 29959) :=
  moveClause r 29959 (sparseMask 0x8f0281029903a7041f063d069b06e7076f099109a909bf09c70a4d0a5f0aed30e330e531233127314d31fb31ff323d323f329f32a132a535c736853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7279 r) rfl
  let h7 := neg h (eq7278 r) rfl
  let h8 := neg h (eq7183 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6731 r) rfl
  let h13 := neg h (eq6730 r) rfl
  let h14 := neg h (eq6699 r) rfl
  let h15 := neg h (eq6697 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq6558 r) rfl
  let h20 := neg h (eq6557 r) rfl
  let h21 := neg h (eq1253 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1226 r) rfl
  let h25 := neg h (eq953 r) rfl
  let h26 := neg h (eq847 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq469 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 2 1 10 3 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_6_us r 2 h12)
    (cut2_10_6_us r 1 h16)
    (cut2_3_6_10s r h7)
    (cut2_5_6_us r 3 h18)
    (cut2_6_z_5s r 6 h19)
    (cut1_2_z_6s r 2 h13)
    (cut1_10_z_us r 2 1 h24)
    (cut1_3_z_10s r 2 h15)
    (cut1_5_z_us r 2 3 h27)
    (cut1_6_z_5s r 2 h20)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_6_z_up r 1 5)
    (cut3_2_10_6s r h6)
    (cut3_1_10_us r 2 h14)
    (cut3_10_z_us r 10 1 h23)
    (cut3_5_10_us r 3 h11)
    (cut3_6_10_5s r h8)
    (cut5_2_z_6s r 3 h17)
    (cut5_1_z_us r 3 2 h30)
    (cut5_10_z_us r 3 1 h22)
    (cut5_3_z_10s r 3 h10)
    (cut5_6_z_us r 3 5 h25)
    (cut6_2_z_us r 5 6 h28)
    (cut6_1_z_us r 5 2 h29)
    (cut6_10_z_us r 5 1 h21)
    (cut6_3_z_10s r 5 h9)
    (cut6_5_z_us r 5 3 h26)

theorem seed29960 (r : Model) : Yes (asgn r) (seeds 29960) :=
  moveClause r 29960 (sparseMask 0x93028102af03bd041f063d06af07b1082d099109a909bf09cd0a4d0a5f0aed30ed30ef31633167318b31fb31ff32513253329f32a132a935c9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7404 r) rfl
  let h7 := neg h (eq7403 r) rfl
  let h8 := neg h (eq7184 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6699 r) rfl
  let h15 := neg h (eq6697 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6623 r) rfl
  let h18 := neg h (eq6621 r) rfl
  let h19 := neg h (eq6563 r) rfl
  let h20 := neg h (eq6562 r) rfl
  let h21 := neg h (eq1256 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1226 r) rfl
  let h25 := neg h (eq1048 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 2 1 10 3 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_7_us r 2 h12)
    (cut2_10_7_us r 1 h16)
    (cut2_3_7_10s r h7)
    (cut2_5_7_us r 3 h18)
    (cut2_7_z_5s r 7 h19)
    (cut1_2_z_7s r 2 h13)
    (cut1_10_z_us r 2 1 h24)
    (cut1_3_z_10s r 2 h15)
    (cut1_5_z_us r 2 3 h27)
    (cut1_7_z_5s r 2 h20)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_7_z_up r 1 5)
    (cut3_2_10_7s r h6)
    (cut3_1_10_us r 2 h14)
    (cut3_10_z_us r 10 1 h23)
    (cut3_5_10_us r 3 h11)
    (cut3_7_10_5s r h8)
    (cut5_2_z_7s r 3 h17)
    (cut5_1_z_us r 3 2 h30)
    (cut5_10_z_us r 3 1 h22)
    (cut5_3_z_10s r 3 h10)
    (cut5_7_z_us r 3 5 h25)
    (cut7_2_z_us r 5 7 h28)
    (cut7_1_z_us r 5 2 h29)
    (cut7_10_z_us r 5 1 h21)
    (cut7_3_z_10s r 5 h9)
    (cut7_5_z_us r 5 3 h26)

theorem seed29961 (r : Model) : Yes (asgn r) (seeds 29961) :=
  moveClause r 29961 (sparseMask 0x97028102c303d1041f04d6063d06c1086508d5099109a909bf09d00a4d0a5f0aed30f730f931a131a531c531fb31ff32673269329f32a135cb38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7502 r) rfl
  let h7 := neg h (eq7501 r) rfl
  let h8 := neg h (eq7185 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6752 r) rfl
  let h12 := neg h (eq6751 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6670 r) rfl
  let h16 := neg h (eq6654 r) rfl
  let h17 := neg h (eq6652 r) rfl
  let h18 := neg h (eq6568 r) rfl
  let h19 := neg h (eq6567 r) rfl
  let h20 := neg h (eq1249 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1226 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq866 r) rfl
  let h25 := neg h (eq800 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq355 r) rfl
  let h28 := neg h (eq322 r) rfl
  let h29 := pos h (eq620 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 1 10 3 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_1_8_us r 2 h11)
    (cut2_10_8_us r 1 h15)
    (cut2_3_8_10s r h7)
    (cut2_5_8_us r 3 h17)
    (cut2_8_z_5s r 8 h18)
    (cut1_2_z_8s r 2 h12)
    (cut1_10_z_us r 2 1 h22)
    (cut1_3_z_10s r 2 h14)
    (cut1_5_z_us r 2 3 h25)
    (cut1_8_z_5s r 2 h19)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_8_z_up r 1 5)
    (cut3_2_10_8s r h6)
    (cut3_1_10_us r 2 h13)
    (cut3_10_z_us r 10 1 h21)
    (cut3_5_10_us r 3 h10)
    (cut3_8_10_5s r h8)
    (cut5_2_z_8s r 3 h16)
    (cut5_1_z_us r 3 2 h28)
    (cut5_10_z_us r 3 1 h20)
    (cut5_3_z_10s r 3 h9)
    (cut5_8_z_us r 3 5 h23)
    (cut8_2_z_us r 5 8 h26)
    (cut8_1_z_us r 5 2 h27)
    (cut8_10_z_up r 5 1 h30)
    (cut8_3_z_10p r 5 h29)
    (cut8_5_z_us r 5 3 h24)

theorem seed29962 (r : Model) : Yes (asgn r) (seeds 29962) :=
  moveClause r 29962 (sparseMask 0x8b02d403e2041f061b06d009210957099109a90a4d0a5f0b113103310d31d731d931db31dd31fb31ff322b322d32ad33873583358538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7572 r) rfl
  let h7 := neg h (eq7571 r) rfl
  let h8 := neg h (eq7150 r) rfl
  let h9 := neg h (eq7149 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6722 r) rfl
  let h13 := neg h (eq6721 r) rfl
  let h14 := neg h (eq6699 r) rfl
  let h15 := neg h (eq6697 r) rfl
  let h16 := neg h (eq6682 r) rfl
  let h17 := neg h (eq6681 r) rfl
  let h18 := neg h (eq6680 r) rfl
  let h19 := neg h (eq6679 r) rfl
  let h20 := neg h (eq6578 r) rfl
  let h21 := neg h (eq6573 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq873 r) rfl
  sixTest r.q 2 1 10 3 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_5_us r 2 h12)
    (cut2_10_5_us r 1 h20)
    (cut2_3_5_10s r h9)
    (cut2_9_5_us r 3 h21)
    (cut2_5_z_9s r 5 h18)
    (cut1_2_z_5s r 2 h13)
    (cut1_10_z_us r 2 1 h23)
    (cut1_3_z_10s r 2 h15)
    (cut1_9_z_us r 2 3 h25)
    (cut1_5_z_9s r 2 h19)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_5_z_up r 1 9)
    (cut3_2_10_5s r h8)
    (cut3_1_10_us r 2 h14)
    (cut3_10_z_us r 10 1 h22)
    (cut3_9_10_us r 3 h11)
    (cut3_5_10_9s r h7)
    (cut9_2_z_up r 3 5 h27)
    (cut9_1_z_up r 3 2 h26)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h28)
    (cut5_2_9_us r 5 h16)
    (cut5_1_9_us r 2 h17)
    (cut5_10_9_us r 1 h10)
    (cut5_3_9_10s r h6)
    (cut5_9_z_us r 9 3 h24)

theorem seed29963 (r : Model) : Yes (asgn r) (seeds 29963) :=
  moveClause r 29963 (sparseMask 0x9702c202d403d003e2041f087308f60921096e099109a90a4d0a5f0b1131bd31c531ef31f131fb31ff3267326932ad3843384538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7502 r) rfl
  let h8 := neg h (eq7501 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq6666 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1226 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 10 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_8_us r 2 h10)
    (cut2_10_8_us r 1 h16)
    (cut2_3_8_10s r h8)
    (cut2_9_8_us r 3 h17)
    (cut2_8_z_9s r 8 h14)
    (cut1_2_z_8s r 2 h11)
    (cut1_10_z_us r 2 1 h19)
    (cut1_3_z_10s r 2 h13)
    (cut1_9_z_us r 2 3 h20)
    (cut1_8_z_9s r 2 h15)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut10_8_z_up r 1 9)
    (cut3_2_10_8s r h7)
    (cut3_1_10_us r 2 h12)
    (cut3_10_z_us r 10 1 h18)
    (cut3_9_10_us r 3 h9)
    (cut3_8_10_9s r h6)
    (cut9_2_z_up r 3 8 h24)
    (cut9_1_z_up r 3 2 h22)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h25)
    (cut8_2_9_up r 8 h23)
    (cut8_1_9_up r 2 h21)
    (cut8_10_9_up r 1)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h26)

theorem seed29964 (r : Model) : Yes (asgn r) (seeds 29964) :=
  moveClause r 29964 (sparseMask 0x8f02d403e2052706f9079e09210961099109b50a4d0a5f0b713143314d31df31e131e331e532033207323d323f330134033689368b38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7281 r) rfl
  let h9 := neg h (eq7280 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6731 r) rfl
  let h13 := neg h (eq6730 r) rfl
  let h14 := neg h (eq6703 r) rfl
  let h15 := neg h (eq6701 r) rfl
  let h16 := neg h (eq6686 r) rfl
  let h17 := neg h (eq6685 r) rfl
  let h18 := neg h (eq6684 r) rfl
  let h19 := neg h (eq6683 r) rfl
  let h20 := neg h (eq6610 r) rfl
  let h21 := neg h (eq6605 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1226 r) rfl
  let h24 := neg h (eq1202 r) rfl
  let h25 := neg h (eq1170 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 2 1 10 4 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_6_us r 2 h12)
    (cut2_10_6_us r 1 h20)
    (cut2_4_6_10s r h9)
    (cut2_9_6_us r 4 h21)
    (cut2_6_z_9s r 6 h18)
    (cut1_2_z_6s r 2 h13)
    (cut1_10_z_us r 2 1 h23)
    (cut1_4_z_10s r 2 h15)
    (cut1_9_z_us r 2 4 h25)
    (cut1_6_z_9s r 2 h19)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_6_z_up r 1 9)
    (cut4_2_10_6s r h8)
    (cut4_1_10_us r 2 h14)
    (cut4_10_z_us r 10 1 h22)
    (cut4_9_10_us r 4 h11)
    (cut4_6_10_9s r h7)
    (cut9_2_z_up r 4 6 h27)
    (cut9_1_z_up r 4 2 h26)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h28)
    (cut6_2_9_us r 6 h16)
    (cut6_1_9_us r 2 h17)
    (cut6_10_9_us r 1 h10)
    (cut6_4_9_10s r h6)
    (cut6_9_z_us r 9 4 h24)

theorem seed29965 (r : Model) : Yes (asgn r) (seeds 29965) :=
  moveClause r 29965 (sparseMask 0x9702c202d403d003e20527087308f60921096e099109b50a4d0a5f0b7131bd31c531ef31f1320332073267326933013847384938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7504 r) rfl
  let h8 := neg h (eq7503 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6752 r) rfl
  let h11 := neg h (eq6751 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq6691 r) rfl
  let h16 := neg h (eq6670 r) rfl
  let h17 := neg h (eq6666 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1226 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 1 10 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_1_8_us r 2 h10)
    (cut2_10_8_us r 1 h16)
    (cut2_4_8_10s r h8)
    (cut2_9_8_us r 4 h17)
    (cut2_8_z_9s r 8 h14)
    (cut1_2_z_8s r 2 h11)
    (cut1_10_z_us r 2 1 h19)
    (cut1_4_z_10s r 2 h13)
    (cut1_9_z_us r 2 4 h20)
    (cut1_8_z_9s r 2 h15)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut10_8_z_up r 1 9)
    (cut4_2_10_8s r h7)
    (cut4_1_10_us r 2 h12)
    (cut4_10_z_us r 10 1 h18)
    (cut4_9_10_us r 4 h9)
    (cut4_8_10_9s r h6)
    (cut9_2_z_up r 4 8 h24)
    (cut9_1_z_up r 4 2 h22)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h25)
    (cut8_2_9_up r 8 h23)
    (cut8_1_9_up r 2 h21)
    (cut8_10_9_up r 1)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h26)

theorem seed29966 (r : Model) : Yes (asgn r) (seeds 29966) :=
  moveClause r 29966 (sparseMask 0x9700dd014501a603ce0423049704d60625066d06be0879097109bf09d009e90a6d0b813095309b31093191319531a131a531bf3225323b32ab33973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7140 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6646 r) rfl
  let h15 := neg h (eq6644 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1249 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq164 r) rfl
  let h25 := neg h (eq112 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 0 5 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_8_us r 2 h15)
    (cut2_0_8_us r 3 h17)
    (cut2_5_8_us r 0 h13)
    (cut2_10_8_5s r h6)
    (cut2_8_z_10s r 8 h10)
    (cut3_2_z_8s r 2 h14)
    (cut3_0_z_us r 2 3 h25)
    (cut3_5_z_us r 2 0 h20)
    (cut3_10_z_5s r 2 h9)
    (cut3_8_z_10s r 2 h8)
    (cut0_2_z_8s r 3 h18)
    (cut0_3_z_us r 3 2 h23)
    (cut0_5_z_us r 3 0 h21)
    (cut0_10_z_5s r 3 h16)
    (cut0_8_z_10s r 3 h11)
    (cut5_2_z_8s r 0 h12)
    (cut5_3_z_us r 0 2 h22)
    (cut5_0_z_us r 0 3 h24)
    (cut5_10_z_us r 0 5 h19)
    (cut5_8_z_10s r 0 h7)
    (cut10_2_z_up r 5 8)
    (cut10_3_z_up r 5 2)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h27)
    (cut8_3_10_up r 2 h28)
    (cut8_0_10_up r 3 h26)
    (cut8_5_10_up r 0 h29)
    (cut8_10_z_up r 10 5 h30)

theorem seed29967 (r : Model) : Yes (asgn r) (seeds 29967) :=
  moveClause r 29967 (sparseMask 0x9b00dd018f042304c507cb0807090f0966097909cd09e90a6d0c0b30a130a7318731c931cd31e931ed31f33229326532ad377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7402 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6674 r) rfl
  let h14 := neg h (eq6672 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6527 r) rfl
  let h17 := neg h (eq6524 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  let h25 := pos h (eq1204 r) rfl
  sixTest r.q 2 3 0 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_9_us r 2 h14)
    (cut2_0_9_us r 3 h16)
    (cut2_7_9_us r 0 h12)
    (cut2_10_9_7s r h6)
    (cut2_9_z_10s r 9 h9)
    (cut3_2_z_9s r 2 h13)
    (cut3_0_z_us r 2 3 h24)
    (cut3_7_z_us r 2 0 h19)
    (cut3_10_z_7s r 2 h8)
    (cut3_9_z_10s r 2 h7)
    (cut0_2_z_9s r 3 h17)
    (cut0_3_z_us r 3 2 h22)
    (cut0_7_z_us r 3 0 h20)
    (cut0_10_z_7s r 3 h15)
    (cut0_9_z_10s r 3 h10)
    (cut7_2_z_9s r 0 h11)
    (cut7_3_z_us r 0 2 h21)
    (cut7_0_z_us r 0 3 h23)
    (cut7_10_z_us r 0 7 h18)
    (cut7_9_z_10p r 0 h25)
    (cut10_2_z_up r 7 9)
    (cut10_3_z_up r 7 2)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_0_10_up r 3)
    (cut9_7_10_up r 0)
    (cut9_10_z_up r 10 7)

theorem seed29968 (r : Model) : Yes (asgn r) (seeds 29968) :=
  moveClause r 29968 (sparseMask 0x9300dd01ab01c003d103e2042304d904ea07c1084a0856087d08b308ee08f609090968096e09e90a6d0c4d3089308f315331573177317b318331b931e931ed327b328f32913767) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6664 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6615 r) rfl
  let h17 := neg h (eq6613 r) rfl
  let h18 := neg h (eq6515 r) rfl
  let h19 := neg h (eq6512 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq531 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq112 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq498 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 0 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h17)
    (cut2_0_7_us r 3 h18)
    (cut2_8_7_us r 0 h15)
    (cut2_9_7_8s r h6)
    (cut2_7_z_9s r 7 h11)
    (cut3_2_z_7s r 2 h16)
    (cut3_0_z_us r 2 3 h26)
    (cut3_8_z_us r 2 0 h20)
    (cut3_9_z_8s r 2 h9)
    (cut3_7_z_9s r 2 h8)
    (cut0_2_z_7s r 3 h19)
    (cut0_3_z_us r 3 2 h23)
    (cut0_8_z_us r 3 0 h21)
    (cut0_9_z_8s r 3 h12)
    (cut0_7_z_9s r 3 h14)
    (cut8_2_z_us r 0 7 h24)
    (cut8_3_z_us r 0 2 h22)
    (cut8_0_z_us r 0 3 h25)
    (cut8_9_z_up r 0 8 h35)
    (cut8_7_z_9p r 0 h30)
    (cut9_2_z_up r 8 7 h28)
    (cut9_3_z_up r 8 2 h29)
    (cut9_0_z_up r 8 3 h27)
    (cut9_8_z_up r 8 0 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_2_9_us r 7 h10)
    (cut7_3_9_us r 2 h7)
    (cut7_0_9_us r 3 h13)
    (cut7_8_9_up r 0 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed29969 (r : Model) : Yes (asgn r) (seeds 29969) :=
  moveClause r 29969 (sparseMask 0x9700dd01ab03d1042304d9062106be0865098509a909bf09d009e90a6d0ccb3095309b30f530f93107310f3191319531c53237329f32a13397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq1076 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6727 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6579 r) rfl
  let h16 := neg h (eq6575 r) rfl
  let h17 := neg h (eq6568 r) rfl
  let h18 := neg h (eq6566 r) rfl
  let h19 := neg h (eq6521 r) rfl
  let h20 := neg h (eq6518 r) rfl
  let h21 := neg h (eq1249 r) rfl
  let h22 := neg h (eq1238 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq531 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq112 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 0 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_3_8_us r 2 h14)
    (cut2_0_8_us r 3 h19)
    (cut2_10_8_us r 0 h12)
    (cut2_5_8_10s r h7)
    (cut2_8_z_5s r 8 h17)
    (cut3_2_z_8s r 2 h13)
    (cut3_0_z_us r 2 3 h28)
    (cut3_10_z_us r 2 0 h22)
    (cut3_5_z_10s r 2 h10)
    (cut3_8_z_5s r 2 h11)
    (cut0_2_z_8s r 3 h20)
    (cut0_3_z_us r 3 2 h25)
    (cut0_10_z_us r 3 0 h23)
    (cut0_5_z_10s r 3 h16)
    (cut0_8_z_5s r 3 h18)
    (cut10_2_z_up r 0 8)
    (cut10_3_z_up r 0 2)
    (cut10_0_z_up r 0 3)
    (cut10_5_z_up r 0 10)
    (cut10_8_z_up r 0 5)
    (cut5_2_10_8s r h6)
    (cut5_3_10_us r 2 h9)
    (cut5_0_10_us r 3 h15)
    (cut5_10_z_us r 10 0 h21)
    (cut5_8_10_us r 5 h8)
    (cut8_2_z_us r 5 8 h26)
    (cut8_3_z_us r 5 2 h24)
    (cut8_0_z_us r 5 3 h27)
    (cut8_10_z_up r 5 0 h30)
    (cut8_5_z_10p r 5 h29)

theorem seed29970 (r : Model) : Yes (asgn r) (seeds 29970) :=
  moveClause r 29970 (sparseMask 0x8f02450281043f0497063d066d06ff097109bf09c70a1d0a6d0ac3310b31133117312331273213321532173219323b323d323f32a332a5338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6731 r) rfl
  let h12 := neg h (eq6730 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6712 r) rfl
  let h15 := neg h (eq6711 r) rfl
  let h16 := neg h (eq6710 r) rfl
  let h17 := neg h (eq6709 r) rfl
  let h18 := neg h (eq6591 r) rfl
  let h19 := neg h (eq6589 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq6577 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq824 r) rfl
  let h26 := neg h (eq800 r) rfl
  let h27 := neg h (eq589 r) rfl
  let h28 := neg h (eq545 r) rfl
  let h29 := neg h (eq322 r) rfl
  let h30 := neg h (eq292 r) rfl
  sixTest r.q 2 3 1 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h21)
    (cut2_1_6_us r 3 h11)
    (cut2_5_6_us r 1 h19)
    (cut2_10_6_5s r h6)
    (cut2_6_z_10s r 6 h16)
    (cut3_2_z_6s r 2 h20)
    (cut3_1_z_us r 2 3 h30)
    (cut3_5_z_us r 2 1 h25)
    (cut3_10_z_5s r 2 h13)
    (cut3_6_z_10s r 2 h10)
    (cut1_2_z_6s r 3 h12)
    (cut1_3_z_us r 3 2 h28)
    (cut1_5_z_us r 3 1 h26)
    (cut1_10_z_5s r 3 h22)
    (cut1_6_z_10s r 3 h17)
    (cut5_2_z_6s r 1 h18)
    (cut5_3_z_us r 1 2 h27)
    (cut5_1_z_us r 1 3 h29)
    (cut5_10_z_us r 1 5 h24)
    (cut5_6_z_10s r 1 h8)
    (cut10_2_z_up r 5 6)
    (cut10_3_z_up r 5 2)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut6_2_10_us r 6 h14)
    (cut6_3_10_us r 2 h9)
    (cut6_1_10_us r 3 h15)
    (cut6_5_10_us r 1 h7)
    (cut6_10_z_us r 10 5 h23)

theorem seed29971 (r : Model) : Yes (asgn r) (seeds 29971) :=
  moveClause r 29971 (sparseMask 0x930245029902af03bd043f04af04c50609069b06af07190745076f078107b1083d0a2b0a6d0ac330ed30ef3121312531533157316b316f32353245324732513253334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6615 r) rfl
  let h17 := neg h (eq6613 r) rfl
  let h18 := neg h (eq6590 r) rfl
  let h19 := neg h (eq6588 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6562 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq932 r) rfl
  let h26 := neg h (eq910 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq601 r) rfl
  let h31 := neg h (eq545 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq345 r) rfl
  let h34 := neg h (eq334 r) rfl
  let h35 := neg h (eq292 r) rfl
  sixTest r.q 2 3 1 6 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_3_7_us r 2 h17)
    (cut2_1_7_us r 3 h9)
    (cut2_6_7_us r 1 h15)
    (cut2_5_7_6s r h7)
    (cut2_7_z_5s r 7 h20)
    (cut3_2_z_7s r 2 h16)
    (cut3_1_z_us r 2 3 h35)
    (cut3_6_z_us r 2 1 h25)
    (cut3_5_z_6s r 2 h12)
    (cut3_7_z_5s r 2 h13)
    (cut1_2_z_7s r 3 h10)
    (cut1_3_z_us r 3 2 h31)
    (cut1_6_z_us r 3 1 h26)
    (cut1_5_z_6s r 3 h19)
    (cut1_7_z_5s r 3 h21)
    (cut6_2_z_7s r 1 h14)
    (cut6_3_z_us r 1 2 h30)
    (cut6_1_z_us r 1 3 h34)
    (cut6_5_z_us r 1 6 h28)
    (cut6_7_z_us r 1 5 h22)
    (cut5_2_6_7s r h6)
    (cut5_3_6_us r 2 h11)
    (cut5_1_6_us r 3 h18)
    (cut5_6_z_us r 6 1 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_2_z_us r 5 7 h32)
    (cut7_3_z_us r 5 2 h29)
    (cut7_1_z_us r 5 3 h33)
    (cut7_6_z_us r 5 1 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed29972 (r : Model) : Yes (asgn r) (seeds 29972) :=
  moveClause r 29972 (sparseMask 0x8f0245029902af03a703bd043f04af04c5060f06af06e7078107df0807082d083d0a370a6d0ac330e330e531133117312f316131653233323d323f3259325b3351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6731 r) rfl
  let h13 := neg h (eq6730 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq6595 r) rfl
  let h18 := neg h (eq6583 r) rfl
  let h19 := neg h (eq6581 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6557 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq545 r) rfl
  let h31 := neg h (eq480 r) rfl
  let h32 := neg h (eq469 r) rfl
  let h33 := neg h (eq345 r) rfl
  let h34 := neg h (eq334 r) rfl
  let h35 := neg h (eq292 r) rfl
  sixTest r.q 2 3 1 7 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_3_6_us r 2 h19)
    (cut2_1_6_us r 3 h12)
    (cut2_7_6_us r 1 h17)
    (cut2_5_6_7s r h7)
    (cut2_6_z_5s r 6 h20)
    (cut3_2_z_6s r 2 h18)
    (cut3_1_z_us r 2 3 h35)
    (cut3_7_z_us r 2 1 h24)
    (cut3_5_z_7s r 2 h11)
    (cut3_6_z_5s r 2 h14)
    (cut1_2_z_6s r 3 h13)
    (cut1_3_z_us r 3 2 h30)
    (cut1_7_z_us r 3 1 h25)
    (cut1_5_z_7s r 3 h16)
    (cut1_6_z_5s r 3 h21)
    (cut7_2_z_us r 1 6 h31)
    (cut7_3_z_us r 1 2 h28)
    (cut7_1_z_us r 1 3 h33)
    (cut7_5_z_us r 1 7 h27)
    (cut7_6_z_us r 1 5 h26)
    (cut5_2_7_6s r h6)
    (cut5_3_7_us r 2 h10)
    (cut5_1_7_us r 3 h15)
    (cut5_7_z_us r 7 1 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_2_z_us r 5 6 h32)
    (cut6_3_z_us r 5 2 h29)
    (cut6_1_z_us r 5 3 h34)
    (cut6_7_z_us r 5 1 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed29973 (r : Model) : Yes (asgn r) (seeds 29973) :=
  moveClause r 29973 (sparseMask 0x8f024502af03bd043f04c506ff07df0807097909cd0a370a6d0ac331133117312f31893213321532173219323d323f326532a332a533e734073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6731 r) rfl
  let h14 := neg h (eq6730 r) rfl
  let h15 := neg h (eq6712 r) rfl
  let h16 := neg h (eq6711 r) rfl
  let h17 := neg h (eq6710 r) rfl
  let h18 := neg h (eq6709 r) rfl
  let h19 := neg h (eq6640 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1029 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq545 r) rfl
  let h28 := neg h (eq480 r) rfl
  let h29 := neg h (eq345 r) rfl
  let h30 := neg h (eq292 r) rfl
  sixTest r.q 2 3 1 7 10 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h22)
    (cut2_1_6_us r 3 h13)
    (cut2_7_6_us r 1 h20)
    (cut2_10_6_7s r h6)
    (cut2_6_z_10s r 6 h17)
    (cut3_2_z_6s r 2 h21)
    (cut3_1_z_us r 2 3 h30)
    (cut3_7_z_us r 2 1 h24)
    (cut3_10_z_7s r 2 h12)
    (cut3_6_z_10s r 2 h11)
    (cut1_2_z_6s r 3 h14)
    (cut1_3_z_us r 3 2 h27)
    (cut1_7_z_us r 3 1 h25)
    (cut1_10_z_7s r 3 h19)
    (cut1_6_z_10s r 3 h18)
    (cut7_2_z_us r 1 6 h28)
    (cut7_3_z_us r 1 2 h26)
    (cut7_1_z_us r 1 3 h29)
    (cut7_10_z_us r 1 7 h23)
    (cut7_6_z_10s r 1 h7)
    (cut10_2_z_up r 7 6)
    (cut10_3_z_up r 7 2)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_us r 6 h15)
    (cut6_3_10_us r 2 h10)
    (cut6_1_10_us r 3 h16)
    (cut6_7_10_us r 1 h8)
    (cut6_10_z_7s r 10 h9)

theorem seed29974 (r : Model) : Yes (asgn r) (seeds 29974) :=
  moveClause r 29974 (sparseMask 0x93024502c303d1043f04d907c70848088f08b308ec097d09cc09d00a410a6d0ac331533157317731c3321b321d321f322132513253327d32a732a93769) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6741 r) rfl
  let h11 := neg h (eq6740 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1097 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq545 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq292 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 1 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_1_7_us r 3 h10)
    (cut2_8_7_us r 1 h17)
    (cut2_10_7_8s r h6)
    (cut2_7_z_10s r 7 h14)
    (cut3_2_z_7s r 2 h18)
    (cut3_1_z_us r 2 3 h26)
    (cut3_8_z_us r 2 1 h20)
    (cut3_10_z_8s r 2 h9)
    (cut3_7_z_10s r 2 h8)
    (cut1_2_z_7s r 3 h11)
    (cut1_3_z_us r 3 2 h23)
    (cut1_8_z_us r 3 1 h21)
    (cut1_10_z_8s r 3 h16)
    (cut1_7_z_10s r 3 h15)
    (cut8_2_z_us r 1 7 h24)
    (cut8_3_z_us r 1 2 h22)
    (cut8_1_z_us r 1 3 h25)
    (cut8_10_z_up r 1 8 h30)
    (cut8_7_z_10p r 1 h27)
    (cut10_2_z_up r 8 7)
    (cut10_3_z_up r 8 2)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h12)
    (cut7_3_10_us r 2 h7)
    (cut7_1_10_us r 3 h13)
    (cut7_8_10_up r 1 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed29975 (r : Model) : Yes (asgn r) (seeds 29975) :=
  moveClause r 29975 (sparseMask 0x8b03bd04c5051505c706210807081b09a909bf09cd0a6d0b030b7530d130d530ef310d320d321132553257329f32a132d1339133933557355937db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq7128 r) rfl
  let h9 := neg h (eq7127 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6780 r) rfl
  let h14 := neg h (eq6779 r) rfl
  let h15 := neg h (eq6743 r) rfl
  let h16 := neg h (eq6742 r) rfl
  let h17 := neg h (eq6708 r) rfl
  let h18 := neg h (eq6706 r) rfl
  let h19 := neg h (eq6578 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1249 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq1039 r) rfl
  let h27 := neg h (eq1029 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 2 3 7 4 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_5_us r 2 h22)
    (cut2_7_5_us r 3 h20)
    (cut2_4_5_7s r h9)
    (cut2_10_5_us r 4 h19)
    (cut2_5_z_10s r 5 h18)
    (cut3_2_z_5s r 2 h21)
    (cut3_7_z_us r 2 3 h27)
    (cut3_4_z_7s r 2 h16)
    (cut3_10_z_us r 2 4 h25)
    (cut3_5_z_10s r 2 h14)
    (cut7_2_z_us r 3 5 h30)
    (cut7_3_z_us r 3 2 h29)
    (cut7_4_z_us r 3 7 h28)
    (cut7_10_z_us r 3 4 h23)
    (cut7_5_z_10s r 3 h10)
    (cut4_2_7_5s r h8)
    (cut4_3_7_us r 2 h15)
    (cut4_7_z_us r 7 3 h26)
    (cut4_10_7_us r 4 h12)
    (cut4_5_7_10s r h7)
    (cut10_2_z_up r 4 5)
    (cut10_3_z_up r 4 2)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h17)
    (cut5_3_10_us r 2 h13)
    (cut5_7_10_us r 3 h11)
    (cut5_4_10_7s r h6)
    (cut5_10_z_us r 10 4 h24)

theorem seed29976 (r : Model) : Yes (asgn r) (seeds 29976) :=
  moveClause r 29976 (sparseMask 0x8f03bd04c5051505c706ff0807081b09a909c709cd0a6d0b030b7531133117312f314d321532193255325732a332a532d1340734093653365537df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq7254 r) rfl
  let h9 := neg h (eq7253 r) rfl
  let h10 := neg h (eq6960 r) rfl
  let h11 := neg h (eq6959 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6743 r) rfl
  let h16 := neg h (eq6742 r) rfl
  let h17 := neg h (eq6712 r) rfl
  let h18 := neg h (eq6710 r) rfl
  let h19 := neg h (eq6610 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq1039 r) rfl
  let h27 := neg h (eq1029 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 2 3 7 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h22)
    (cut2_7_6_us r 3 h20)
    (cut2_4_6_7s r h9)
    (cut2_10_6_us r 4 h19)
    (cut2_6_z_10s r 6 h18)
    (cut3_2_z_6s r 2 h21)
    (cut3_7_z_us r 2 3 h27)
    (cut3_4_z_7s r 2 h16)
    (cut3_10_z_us r 2 4 h25)
    (cut3_6_z_10s r 2 h14)
    (cut7_2_z_us r 3 6 h30)
    (cut7_3_z_us r 3 2 h29)
    (cut7_4_z_us r 3 7 h28)
    (cut7_10_z_us r 3 4 h23)
    (cut7_6_z_10s r 3 h10)
    (cut4_2_7_6s r h8)
    (cut4_3_7_us r 2 h15)
    (cut4_7_z_us r 7 3 h26)
    (cut4_10_7_us r 4 h12)
    (cut4_6_7_10s r h7)
    (cut10_2_z_up r 4 6)
    (cut10_3_z_up r 4 2)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h17)
    (cut6_3_10_us r 2 h13)
    (cut6_7_10_us r 3 h11)
    (cut6_4_10_7s r h6)
    (cut6_10_z_us r 10 4 h24)

theorem seed29977 (r : Model) : Yes (asgn r) (seeds 29977) :=
  moveClause r 29977 (sparseMask 0x8f03bd03d104c504d9051b05db06ed078107910807083d084b08b308c508ef0a6d0b0b0b6331133117312f3139316b316f325d325f326b326d32db32dd33df3665366737c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7440 r) rfl
  let h7 := neg h (eq7439 r) rfl
  let h8 := neg h (eq7263 r) rfl
  let h9 := neg h (eq7262 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6809 r) rfl
  let h13 := neg h (eq6754 r) rfl
  let h14 := neg h (eq6753 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq1056 r) rfl
  let h28 := neg h (eq1029 r) rfl
  let h29 := neg h (eq970 r) rfl
  let h30 := neg h (eq962 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq622 r) rfl
  let h33 := neg h (eq612 r) rfl
  let h34 := neg h (eq490 r) rfl
  let h35 := neg h (eq480 r) rfl
  sixTest r.q 2 3 8 4 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h22)
    (cut2_8_6_us r 3 h19)
    (cut2_4_6_8s r h9)
    (cut2_7_6_us r 4 h20)
    (cut2_6_z_7s r 6 h18)
    (cut3_2_z_6s r 2 h21)
    (cut3_8_z_us r 2 3 h25)
    (cut3_4_z_8s r 2 h14)
    (cut3_7_z_us r 2 4 h28)
    (cut3_6_z_7s r 2 h16)
    (cut8_2_z_us r 3 6 h34)
    (cut8_3_z_us r 3 2 h32)
    (cut8_4_z_us r 3 8 h31)
    (cut8_7_z_us r 3 4 h26)
    (cut8_6_z_us r 3 7 h29)
    (cut4_2_8_6s r h8)
    (cut4_3_8_us r 2 h13)
    (cut4_8_z_us r 8 3 h24)
    (cut4_7_8_us r 4 h12)
    (cut4_6_8_7s r h7)
    (cut7_2_z_us r 4 6 h35)
    (cut7_3_z_us r 4 2 h33)
    (cut7_8_z_us r 4 3 h23)
    (cut7_4_z_8s r 4 h11)
    (cut7_6_z_us r 4 7 h30)
    (cut6_2_7_us r 6 h17)
    (cut6_3_7_us r 2 h15)
    (cut6_8_7_us r 3 h10)
    (cut6_4_7_8s r h6)
    (cut6_7_z_us r 7 4 h27)

theorem seed29978 (r : Model) : Yes (asgn r) (seeds 29978) :=
  moveClause r 29978 (sparseMask 0x8f03d103e204d904ea051b05db05ec06f90790079e08b308c508f6093d0961096e0a6d0b0b0b71311331173139314331e131e5326b326d328b328d32df33ff36653667387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq7263 r) rfl
  let h9 := neg h (eq7262 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6754 r) rfl
  let h15 := neg h (eq6753 r) rfl
  let h16 := neg h (eq6686 r) rfl
  let h17 := neg h (eq6684 r) rfl
  let h18 := neg h (eq6605 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1202 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq969 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 8 4 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h21)
    (cut2_8_6_us r 3 h19)
    (cut2_4_6_8s r h9)
    (cut2_9_6_us r 4 h18)
    (cut2_6_z_9s r 6 h17)
    (cut3_2_z_6s r 2 h20)
    (cut3_8_z_us r 2 3 h25)
    (cut3_4_z_8s r 2 h15)
    (cut3_9_z_us r 2 4 h23)
    (cut3_6_z_9s r 2 h13)
    (cut8_2_z_us r 3 6 h28)
    (cut8_3_z_us r 3 2 h27)
    (cut8_4_z_us r 3 8 h26)
    (cut8_9_z_up r 3 4 h35)
    (cut8_6_z_9p r 3 h32)
    (cut4_2_8_6s r h8)
    (cut4_3_8_us r 2 h14)
    (cut4_8_z_us r 8 3 h24)
    (cut4_9_8_us r 4 h11)
    (cut4_6_8_9s r h7)
    (cut9_2_z_up r 4 6 h29)
    (cut9_3_z_up r 4 2 h30)
    (cut9_8_z_up r 4 3 h34)
    (cut9_4_z_up r 4 8 h31)
    (cut9_6_z_up r 4 9 h33)
    (cut6_2_9_us r 6 h16)
    (cut6_3_9_us r 2 h12)
    (cut6_8_9_us r 3 h10)
    (cut6_4_9_8s r h6)
    (cut6_9_z_us r 9 4 h22)

theorem seed29979 (r : Model) : Yes (asgn r) (seeds 29979) :=
  moveClause r 29979 (sparseMask 0x9303d103e204d904ea051b05c605db05ec07c1084a085608b308c508ee08f6093d0969096e0a6d0b0b0b71315331573177318131e931ed326b326d328f329132df375b375d387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq7386 r) rfl
  let h8 := neg h (eq7385 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq6636 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := neg h (eq1184 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq740 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 8 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_8_7_us r 3 h17)
    (cut2_4_7_8s r h8)
    (cut2_9_7_us r 4 h16)
    (cut2_7_z_9s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_8_z_us r 2 3 h23)
    (cut3_4_z_8s r 2 h13)
    (cut3_9_z_us r 2 4 h21)
    (cut3_7_z_9s r 2 h11)
    (cut8_2_z_us r 3 7 h26)
    (cut8_3_z_us r 3 2 h25)
    (cut8_4_z_us r 3 8 h24)
    (cut8_9_z_up r 3 4 h35)
    (cut8_7_z_9p r 3 h31)
    (cut4_2_8_7s r h7)
    (cut4_3_8_us r 2 h12)
    (cut4_8_z_us r 8 3 h22)
    (cut4_9_8_us r 4 h9)
    (cut4_7_8_9s r h6)
    (cut9_2_z_up r 4 7 h27)
    (cut9_3_z_up r 4 2 h28)
    (cut9_8_z_up r 4 3 h34)
    (cut9_4_z_up r 4 8 h30)
    (cut9_7_z_up r 4 9 h32)
    (cut7_2_9_us r 7 h14)
    (cut7_3_9_us r 2 h10)
    (cut7_8_9_up r 3 h33)
    (cut7_4_9_8p r h29)
    (cut7_9_z_us r 9 4 h20)

theorem seed29980 (r : Model) : Yes (asgn r) (seeds 29980) :=
  moveClause r 29980 (sparseMask 0x8b03d104d9051b05db062106be08b308c509a909bf09d00a6d0b0b0b7530d130d530f9310d320d3211326b326d329f32a132e133973567356938833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7534 r) rfl
  let h7 := neg h (eq7533 r) rfl
  let h8 := neg h (eq7136 r) rfl
  let h9 := neg h (eq7135 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6754 r) rfl
  let h15 := neg h (eq6753 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 8 4 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_5_us r 2 h21)
    (cut2_8_5_us r 3 h19)
    (cut2_4_5_8s r h9)
    (cut2_10_5_us r 4 h18)
    (cut2_5_z_10s r 5 h17)
    (cut3_2_z_5s r 2 h20)
    (cut3_8_z_us r 2 3 h25)
    (cut3_4_z_8s r 2 h15)
    (cut3_10_z_us r 2 4 h23)
    (cut3_5_z_10s r 2 h13)
    (cut8_2_z_us r 3 5 h28)
    (cut8_3_z_us r 3 2 h27)
    (cut8_4_z_us r 3 8 h26)
    (cut8_10_z_up r 3 4 h30)
    (cut8_5_z_10p r 3 h29)
    (cut4_2_8_5s r h8)
    (cut4_3_8_us r 2 h14)
    (cut4_8_z_us r 8 3 h24)
    (cut4_10_8_us r 4 h11)
    (cut4_5_8_10s r h7)
    (cut10_2_z_up r 4 5)
    (cut10_3_z_up r 4 2)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h16)
    (cut5_3_10_us r 2 h12)
    (cut5_8_10_us r 3 h10)
    (cut5_4_10_8s r h6)
    (cut5_10_z_us r 10 4 h22)

theorem seed29981 (r : Model) : Yes (asgn r) (seeds 29981) :=
  moveClause r 29981 (sparseMask 0x9303d104d9051b05c405db07c7084808b308c508ec09a909cd09d00a6d0b0b0b75315331573177318b321d3221326b326d32a732a932e1375b375d388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7537 r) rfl
  let h7 := neg h (eq7386 r) rfl
  let h8 := neg h (eq7385 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq739 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 8 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_8_7_us r 3 h17)
    (cut2_4_7_8s r h8)
    (cut2_10_7_us r 4 h16)
    (cut2_7_z_10s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_8_z_us r 2 3 h23)
    (cut3_4_z_8s r 2 h13)
    (cut3_10_z_us r 2 4 h21)
    (cut3_7_z_10s r 2 h11)
    (cut8_2_z_us r 3 7 h26)
    (cut8_3_z_us r 3 2 h25)
    (cut8_4_z_us r 3 8 h24)
    (cut8_10_z_up r 3 4 h30)
    (cut8_7_z_10p r 3 h28)
    (cut4_2_8_7s r h7)
    (cut4_3_8_us r 2 h12)
    (cut4_8_z_us r 8 3 h22)
    (cut4_10_8_us r 4 h9)
    (cut4_7_8_10s r h6)
    (cut10_2_z_up r 4 7)
    (cut10_3_z_up r 4 2)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h14)
    (cut7_3_10_us r 2 h10)
    (cut7_8_10_up r 3 h29)
    (cut7_4_10_8p r h27)
    (cut7_10_z_us r 10 4 h20)

theorem seed29982 (r : Model) : Yes (asgn r) (seeds 29982) :=
  moveClause r 29982 (sparseMask 0x8b03a703e204af04ea052105ec0609069b06d00745076f079e093d094b09610a6d0b110b5930d130d530e5310331233127324532473283328532e732e933493577357936e336e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7326 r) rfl
  let h7 := neg h (eq7325 r) rfl
  let h8 := neg h (eq7144 r) rfl
  let h9 := neg h (eq7143 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6766 r) rfl
  let h14 := neg h (eq6765 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6550 r) rfl
  let h22 := neg h (eq6548 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq932 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq469 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 2 3 9 4 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_5_us r 2 h22)
    (cut2_9_5_us r 3 h19)
    (cut2_4_5_9s r h9)
    (cut2_6_5_us r 4 h20)
    (cut2_5_z_6s r 5 h18)
    (cut3_2_z_5s r 2 h21)
    (cut3_9_z_us r 2 3 h25)
    (cut3_4_z_9s r 2 h14)
    (cut3_6_z_us r 2 4 h27)
    (cut3_5_z_6s r 2 h16)
    (cut9_2_z_up r 3 5 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_4_z_up r 3 9 h33)
    (cut9_6_z_up r 3 4 h35)
    (cut9_5_z_up r 3 6 h34)
    (cut4_2_9_5s r h8)
    (cut4_3_9_us r 2 h13)
    (cut4_9_z_us r 9 3 h24)
    (cut4_6_9_us r 4 h12)
    (cut4_5_9_6s r h7)
    (cut6_2_z_us r 4 5 h30)
    (cut6_3_z_us r 4 2 h29)
    (cut6_9_z_us r 4 3 h23)
    (cut6_4_z_9s r 4 h11)
    (cut6_5_z_us r 4 6 h28)
    (cut5_2_6_us r 5 h17)
    (cut5_3_6_us r 2 h15)
    (cut5_9_6_us r 3 h10)
    (cut5_4_6_9s r h6)
    (cut5_6_z_us r 6 4 h26)

theorem seed29983 (r : Model) : Yes (asgn r) (seeds 29983) :=
  moveClause r 29983 (sparseMask 0x8f03bd03e204c504ea052105ec06ed0781079e0807083d0856093d094b09690a6d0b110b6331133117312f3143316b316f325d325f3283328532eb32ed33e33677367937d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7446 r) rfl
  let h7 := neg h (eq7445 r) rfl
  let h8 := neg h (eq7272 r) rfl
  let h9 := neg h (eq7271 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6817 r) rfl
  let h13 := neg h (eq6766 r) rfl
  let h14 := neg h (eq6765 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6605 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1029 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 3 9 4 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h22)
    (cut2_9_6_us r 3 h19)
    (cut2_4_6_9s r h9)
    (cut2_7_6_us r 4 h20)
    (cut2_6_z_7s r 6 h18)
    (cut3_2_z_6s r 2 h21)
    (cut3_9_z_us r 2 3 h25)
    (cut3_4_z_9s r 2 h14)
    (cut3_7_z_us r 2 4 h27)
    (cut3_6_z_7s r 2 h16)
    (cut9_2_z_up r 3 6 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_4_z_up r 3 9 h33)
    (cut9_7_z_up r 3 4 h35)
    (cut9_6_z_up r 3 7 h34)
    (cut4_2_9_6s r h8)
    (cut4_3_9_us r 2 h13)
    (cut4_9_z_us r 9 3 h24)
    (cut4_7_9_us r 4 h12)
    (cut4_6_9_7s r h7)
    (cut7_2_z_us r 4 6 h30)
    (cut7_3_z_us r 4 2 h29)
    (cut7_9_z_us r 4 3 h23)
    (cut7_4_z_9s r 4 h11)
    (cut7_6_z_us r 4 7 h28)
    (cut6_2_7_us r 6 h17)
    (cut6_3_7_us r 2 h15)
    (cut6_9_7_us r 3 h10)
    (cut6_4_7_9s r h6)
    (cut6_7_z_us r 7 4 h26)

theorem seed29984 (r : Model) : Yes (asgn r) (seeds 29984) :=
  moveClause r 29984 (sparseMask 0x8f03d103e204d904ea052105da05ec06f30791079e08b308e308f6093d094b096e0a6d0b110b6b311331173139314331a931ad327332753283328532ef33f136773679387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq7272 r) rfl
  let h9 := neg h (eq7271 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6758 r) rfl
  let h15 := neg h (eq6757 r) rfl
  let h16 := neg h (eq6658 r) rfl
  let h17 := neg h (eq6656 r) rfl
  let h18 := neg h (eq6605 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 9 4 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h21)
    (cut2_9_6_us r 3 h18)
    (cut2_4_6_9s r h9)
    (cut2_8_6_us r 4 h19)
    (cut2_6_z_8s r 6 h17)
    (cut3_2_z_6s r 2 h20)
    (cut3_9_z_us r 2 3 h23)
    (cut3_4_z_9s r 2 h13)
    (cut3_8_z_us r 2 4 h25)
    (cut3_6_z_8s r 2 h15)
    (cut9_2_z_up r 3 6 h29)
    (cut9_3_z_up r 3 2 h30)
    (cut9_4_z_up r 3 9 h32)
    (cut9_8_z_up r 3 4 h34)
    (cut9_6_z_up r 3 8 h33)
    (cut4_2_9_6s r h8)
    (cut4_3_9_us r 2 h12)
    (cut4_9_z_us r 9 3 h22)
    (cut4_8_9_us r 4 h11)
    (cut4_6_9_8s r h7)
    (cut8_2_z_us r 4 6 h28)
    (cut8_3_z_us r 4 2 h27)
    (cut8_9_z_up r 4 3 h35)
    (cut8_4_z_9p r 4 h31)
    (cut8_6_z_us r 4 8 h26)
    (cut6_2_8_us r 6 h16)
    (cut6_3_8_us r 2 h14)
    (cut6_9_8_us r 3 h10)
    (cut6_4_8_9s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed29985 (r : Model) : Yes (asgn r) (seeds 29985) :=
  moveClause r 29985 (sparseMask 0x9303d103e204d904ea052105c605da05ec07bb084b085608b308ef08f6093d094b0968096e0a6d0b110b6b315331573177318131b131b5327732793283328532ef376f3771387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7531 r) rfl
  let h7 := neg h (eq7396 r) rfl
  let h8 := neg h (eq7395 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq6636 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1184 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq740 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 9 4 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_9_7_us r 3 h16)
    (cut2_4_7_9s r h8)
    (cut2_8_7_us r 4 h17)
    (cut2_7_z_8s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_9_z_us r 2 3 h21)
    (cut3_4_z_9s r 2 h11)
    (cut3_8_z_us r 2 4 h23)
    (cut3_7_z_8s r 2 h13)
    (cut9_2_z_up r 3 7 h27)
    (cut9_3_z_up r 3 2 h28)
    (cut9_4_z_up r 3 9 h31)
    (cut9_8_z_up r 3 4 h33)
    (cut9_7_z_up r 3 8 h32)
    (cut4_2_9_7s r h7)
    (cut4_3_9_us r 2 h10)
    (cut4_9_z_us r 9 3 h20)
    (cut4_8_9_us r 4 h9)
    (cut4_7_9_8s r h6)
    (cut8_2_z_us r 4 7 h26)
    (cut8_3_z_us r 4 2 h25)
    (cut8_9_z_up r 4 3 h35)
    (cut8_4_z_9p r 4 h30)
    (cut8_7_z_us r 4 8 h24)
    (cut7_2_8_us r 7 h14)
    (cut7_3_8_us r 2 h12)
    (cut7_9_8_up r 3 h34)
    (cut7_4_8_9p r h29)
    (cut7_8_z_us r 8 4 h22)

theorem seed29986 (r : Model) : Yes (asgn r) (seeds 29986) :=
  moveClause r 29986 (sparseMask 0x8b03e204ea052105ec0621093d094b09a909bf0a6d0b110b7530d130d53103310d320d321132833285329f32a132f1339b3577357938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7578 r) rfl
  let h7 := neg h (eq7577 r) rfl
  let h8 := neg h (eq7144 r) rfl
  let h9 := neg h (eq7143 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6780 r) rfl
  let h13 := neg h (eq6779 r) rfl
  let h14 := neg h (eq6766 r) rfl
  let h15 := neg h (eq6765 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6550 r) rfl
  let h21 := neg h (eq6548 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 2 3 9 4 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_5_us r 2 h21)
    (cut2_9_5_us r 3 h19)
    (cut2_4_5_9s r h9)
    (cut2_10_5_us r 4 h18)
    (cut2_5_z_10s r 5 h17)
    (cut3_2_z_5s r 2 h20)
    (cut3_9_z_us r 2 3 h25)
    (cut3_4_z_9s r 2 h15)
    (cut3_10_z_us r 2 4 h23)
    (cut3_5_z_10s r 2 h13)
    (cut9_2_z_up r 3 5 h26)
    (cut9_3_z_up r 3 2 h27)
    (cut9_4_z_up r 3 9 h28)
    (cut9_10_z_up r 3 4)
    (cut9_5_z_10p r 3)
    (cut4_2_9_5s r h8)
    (cut4_3_9_us r 2 h14)
    (cut4_9_z_us r 9 3 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_5_9_10s r h7)
    (cut10_2_z_up r 4 5)
    (cut10_3_z_up r 4 2)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h16)
    (cut5_3_10_us r 2 h12)
    (cut5_9_10_us r 3 h10)
    (cut5_4_10_9s r h6)
    (cut5_10_z_us r 10 4 h22)

theorem seed29987 (r : Model) : Yes (asgn r) (seeds 29987) :=
  moveClause r 29987 (sparseMask 0x8f03e204ea052105ec06ff093d094b09a909c70a6d0b110b75311331173143314d321532193283328532a332a532f134113677367938df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7272 r) rfl
  let h9 := neg h (eq7271 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6766 r) rfl
  let h15 := neg h (eq6765 r) rfl
  let h16 := neg h (eq6712 r) rfl
  let h17 := neg h (eq6710 r) rfl
  let h18 := neg h (eq6610 r) rfl
  let h19 := neg h (eq6605 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 2 3 9 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h21)
    (cut2_9_6_us r 3 h19)
    (cut2_4_6_9s r h9)
    (cut2_10_6_us r 4 h18)
    (cut2_6_z_10s r 6 h17)
    (cut3_2_z_6s r 2 h20)
    (cut3_9_z_us r 2 3 h25)
    (cut3_4_z_9s r 2 h15)
    (cut3_10_z_us r 2 4 h23)
    (cut3_6_z_10s r 2 h13)
    (cut9_2_z_up r 3 6 h26)
    (cut9_3_z_up r 3 2 h27)
    (cut9_4_z_up r 3 9 h28)
    (cut9_10_z_up r 3 4)
    (cut9_6_z_10p r 3)
    (cut4_2_9_6s r h8)
    (cut4_3_9_us r 2 h14)
    (cut4_9_z_us r 9 3 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_6_9_10s r h7)
    (cut10_2_z_up r 4 6)
    (cut10_3_z_up r 4 2)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h16)
    (cut6_3_10_us r 2 h12)
    (cut6_9_10_us r 3 h10)
    (cut6_4_10_9s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed29988 (r : Model) : Yes (asgn r) (seeds 29988) :=
  moveClause r 29988 (sparseMask 0x9303e204ea052105c205ec07c7093d094b096609a909cd0a6d0b110b75315331573181318b321d32213283328532a732a932f1376f377138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7396 r) rfl
  let h8 := neg h (eq7395 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 3 9 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_9_7_us r 3 h17)
    (cut2_4_7_9s r h8)
    (cut2_10_7_us r 4 h16)
    (cut2_7_z_10s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_9_z_us r 2 3 h23)
    (cut3_4_z_9s r 2 h13)
    (cut3_10_z_us r 2 4 h21)
    (cut3_7_z_10s r 2 h11)
    (cut9_2_z_up r 3 7 h24)
    (cut9_3_z_up r 3 2 h25)
    (cut9_4_z_up r 3 9 h27)
    (cut9_10_z_up r 3 4)
    (cut9_7_z_10p r 3)
    (cut4_2_9_7s r h7)
    (cut4_3_9_us r 2 h12)
    (cut4_9_z_us r 9 3 h22)
    (cut4_10_9_us r 4 h9)
    (cut4_7_9_10s r h6)
    (cut10_2_z_up r 4 7)
    (cut10_3_z_up r 4 2)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h14)
    (cut7_3_10_us r 2 h10)
    (cut7_9_10_up r 3 h28)
    (cut7_4_10_9p r h26)
    (cut7_10_z_us r 10 4 h20)

theorem seed29989 (r : Model) : Yes (asgn r) (seeds 29989) :=
  moveClause r 29989 (sparseMask 0x9703ce03e204d604ea052105ec0879093d094b09a909d00a6d0b110b753191319531bd31c532253283328532ab32f13833383538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7494 r) rfl
  let h8 := neg h (eq7493 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6766 r) rfl
  let h12 := neg h (eq6765 r) rfl
  let h13 := neg h (eq6718 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq6666 r) rfl
  let h16 := neg h (eq6646 r) rfl
  let h17 := neg h (eq6644 r) rfl
  let h18 := neg h (eq1238 r) rfl
  let h19 := neg h (eq1191 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq488 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 9 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_8_us r 2 h17)
    (cut2_9_8_us r 3 h15)
    (cut2_4_8_9s r h8)
    (cut2_10_8_us r 4 h14)
    (cut2_8_z_10s r 8 h13)
    (cut3_2_z_8s r 2 h16)
    (cut3_9_z_us r 2 3 h20)
    (cut3_4_z_9s r 2 h12)
    (cut3_10_z_us r 2 4 h18)
    (cut3_8_z_10s r 2 h10)
    (cut9_2_z_up r 3 8 h22)
    (cut9_3_z_up r 3 2 h24)
    (cut9_4_z_up r 3 9 h25)
    (cut9_10_z_up r 3 4)
    (cut9_8_z_10p r 3)
    (cut4_2_9_8s r h7)
    (cut4_3_9_us r 2 h11)
    (cut4_9_z_us r 9 3 h19)
    (cut4_10_9_us r 4 h9)
    (cut4_8_9_10s r h6)
    (cut10_2_z_up r 4 8)
    (cut10_3_z_up r 4 2)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h21)
    (cut8_3_10_up r 2 h23)
    (cut8_9_10_up r 3)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h26)

theorem seed29990 (r : Model) : Yes (asgn r) (seeds 29990) :=
  moveClause r 29990 (sparseMask 0x8f03bd04c5052706ed07810807083d09a909b509cd0a6d0b150b6331133117312f314d316b316f325d325f329b329d32fb32fd33e73689368b37df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq7281 r) rfl
  let h9 := neg h (eq7280 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6825 r) rfl
  let h13 := neg h (eq6778 r) rfl
  let h14 := neg h (eq6777 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6610 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6583 r) rfl
  let h22 := neg h (eq6581 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1029 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 2 3 10 4 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h22)
    (cut2_10_6_us r 3 h19)
    (cut2_4_6_10s r h9)
    (cut2_7_6_us r 4 h20)
    (cut2_6_z_7s r 6 h18)
    (cut3_2_z_6s r 2 h21)
    (cut3_10_z_us r 2 3 h25)
    (cut3_4_z_10s r 2 h14)
    (cut3_7_z_us r 2 4 h27)
    (cut3_6_z_7s r 2 h16)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut10_6_z_up r 3 7)
    (cut4_2_10_6s r h8)
    (cut4_3_10_us r 2 h13)
    (cut4_10_z_us r 10 3 h24)
    (cut4_7_10_us r 4 h12)
    (cut4_6_10_7s r h7)
    (cut7_2_z_us r 4 6 h30)
    (cut7_3_z_us r 4 2 h29)
    (cut7_10_z_us r 4 3 h23)
    (cut7_4_z_10s r 4 h11)
    (cut7_6_z_us r 4 7 h28)
    (cut6_2_7_us r 6 h17)
    (cut6_3_7_us r 2 h15)
    (cut6_10_7_us r 3 h10)
    (cut6_4_7_10s r h6)
    (cut6_7_z_us r 7 4 h26)

theorem seed29991 (r : Model) : Yes (asgn r) (seeds 29991) :=
  moveClause r 29991 (sparseMask 0x8f03d104d9052705d806f3079108b308e309a909b509d00a6d0b150b6b311331173139314d31a931ad32733275329b329d32ff33f53689368b38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7536 r) rfl
  let h7 := neg h (eq7535 r) rfl
  let h8 := neg h (eq7281 r) rfl
  let h9 := neg h (eq7280 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6758 r) rfl
  let h15 := neg h (eq6757 r) rfl
  let h16 := neg h (eq6658 r) rfl
  let h17 := neg h (eq6656 r) rfl
  let h18 := neg h (eq6610 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6583 r) rfl
  let h21 := neg h (eq6581 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 10 4 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_6_us r 2 h21)
    (cut2_10_6_us r 3 h18)
    (cut2_4_6_10s r h9)
    (cut2_8_6_us r 4 h19)
    (cut2_6_z_8s r 6 h17)
    (cut3_2_z_6s r 2 h20)
    (cut3_10_z_us r 2 3 h23)
    (cut3_4_z_10s r 2 h13)
    (cut3_8_z_us r 2 4 h25)
    (cut3_6_z_8s r 2 h15)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_6_z_up r 3 8)
    (cut4_2_10_6s r h8)
    (cut4_3_10_us r 2 h12)
    (cut4_10_z_us r 10 3 h22)
    (cut4_8_10_us r 4 h11)
    (cut4_6_10_8s r h7)
    (cut8_2_z_us r 4 6 h28)
    (cut8_3_z_us r 4 2 h27)
    (cut8_10_z_up r 4 3 h30)
    (cut8_4_z_10p r 4 h29)
    (cut8_6_z_us r 4 8 h26)
    (cut6_2_8_us r 6 h16)
    (cut6_3_8_us r 2 h14)
    (cut6_10_8_us r 3 h10)
    (cut6_4_8_10s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed29992 (r : Model) : Yes (asgn r) (seeds 29992) :=
  moveClause r 29992 (sparseMask 0x9303d104d9052705c405d807bb084b08b308ef09a909b509cc09d00a6d0b150b6b315331573177318b31b131b532773279329b329d32ff37833785388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7537 r) rfl
  let h7 := neg h (eq7406 r) rfl
  let h8 := neg h (eq7405 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6759 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1115 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq622 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq739 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 3 10 4 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_10_7_us r 3 h16)
    (cut2_4_7_10s r h8)
    (cut2_8_7_us r 4 h17)
    (cut2_7_z_8s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_10_z_us r 2 3 h21)
    (cut3_4_z_10s r 2 h11)
    (cut3_8_z_us r 2 4 h23)
    (cut3_7_z_8s r 2 h13)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_7_z_up r 3 8)
    (cut4_2_10_7s r h7)
    (cut4_3_10_us r 2 h10)
    (cut4_10_z_us r 10 3 h20)
    (cut4_8_10_us r 4 h9)
    (cut4_7_10_8s r h6)
    (cut8_2_z_us r 4 7 h26)
    (cut8_3_z_us r 4 2 h25)
    (cut8_10_z_up r 4 3 h30)
    (cut8_4_z_10p r 4 h28)
    (cut8_7_z_us r 4 8 h24)
    (cut7_2_8_us r 7 h14)
    (cut7_3_8_us r 2 h12)
    (cut7_10_8_up r 3 h29)
    (cut7_4_8_10p r h27)
    (cut7_8_z_us r 8 4 h22)

theorem seed29993 (r : Model) : Yes (asgn r) (seeds 29993) :=
  moveClause r 29993 (sparseMask 0x9303e204ea052705c207c10856093d096909a909b509ca0a6d0b150b71315331573181318b31e931ed328f3291329b329d33013783378538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7581 r) rfl
  let h7 := neg h (eq7406 r) rfl
  let h8 := neg h (eq7405 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6615 r) rfl
  let h19 := neg h (eq6613 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 2 3 10 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_7_us r 2 h19)
    (cut2_10_7_us r 3 h16)
    (cut2_4_7_10s r h8)
    (cut2_9_7_us r 4 h17)
    (cut2_7_z_9s r 7 h15)
    (cut3_2_z_7s r 2 h18)
    (cut3_10_z_us r 2 3 h21)
    (cut3_4_z_10s r 2 h11)
    (cut3_9_z_us r 2 4 h23)
    (cut3_7_z_9s r 2 h13)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_7_z_up r 3 9)
    (cut4_2_10_7s r h7)
    (cut4_3_10_us r 2 h10)
    (cut4_10_z_us r 10 3 h20)
    (cut4_9_10_us r 4 h9)
    (cut4_7_10_9s r h6)
    (cut9_2_z_up r 4 7 h24)
    (cut9_3_z_up r 4 2 h25)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h27)
    (cut7_2_9_us r 7 h14)
    (cut7_3_9_us r 2 h12)
    (cut7_10_9_up r 3 h28)
    (cut7_4_9_10p r h26)
    (cut7_9_z_us r 9 4 h22)

theorem seed29994 (r : Model) : Yes (asgn r) (seeds 29994) :=
  moveClause r 29994 (sparseMask 0x9703d003e204d804ea0527087308f6093d096e09a909b50a6d0b150b713191319531bd31c531f13293329b329d33013847384938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7582 r) rfl
  let h7 := neg h (eq7504 r) rfl
  let h8 := neg h (eq7503 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6773 r) rfl
  let h13 := neg h (eq6692 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq6666 r) rfl
  let h16 := neg h (eq6646 r) rfl
  let h17 := neg h (eq6644 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq630 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 3 10 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_3_8_us r 2 h17)
    (cut2_10_8_us r 3 h14)
    (cut2_4_8_10s r h8)
    (cut2_9_8_us r 4 h15)
    (cut2_8_z_9s r 8 h13)
    (cut3_2_z_8s r 2 h16)
    (cut3_10_z_us r 2 3 h19)
    (cut3_4_z_10s r 2 h11)
    (cut3_9_z_us r 2 4 h20)
    (cut3_8_z_9s r 2 h12)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_8_z_up r 3 9)
    (cut4_2_10_8s r h7)
    (cut4_3_10_us r 2 h10)
    (cut4_10_z_us r 10 3 h18)
    (cut4_9_10_us r 4 h9)
    (cut4_8_10_9s r h6)
    (cut9_2_z_up r 4 8 h22)
    (cut9_3_z_up r 4 2 h24)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h25)
    (cut8_2_9_up r 8 h21)
    (cut8_3_9_up r 2 h23)
    (cut8_10_9_up r 3)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h26)

theorem seed29995 (r : Model) : Yes (asgn r) (seeds 29995) :=
  moveClause r 29995 (sparseMask 0x8f01170145018f03bd052b059905c70625068506af06ed078107b1082d083d09fd0a7d0b81307d308330eb311b311f3123312731293131316b316f32b132c932cb33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7121 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq6591 r) rfl
  let h17 := neg h (eq6589 r) rfl
  let h18 := neg h (eq6587 r) rfl
  let h19 := neg h (eq6585 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6509 r) rfl
  let h22 := neg h (eq6506 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq836 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq718 r) rfl
  let h31 := neg h (eq663 r) rfl
  let h32 := neg h (eq480 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 2 4 0 5 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h19)
    (cut2_0_6_us r 4 h21)
    (cut2_5_6_us r 0 h17)
    (cut2_7_6_5s r h6)
    (cut2_6_z_7s r 6 h13)
    (cut4_2_z_6s r 2 h18)
    (cut4_0_z_us r 2 4 h35)
    (cut4_5_z_us r 2 0 h27)
    (cut4_7_z_5s r 2 h11)
    (cut4_6_z_7s r 2 h10)
    (cut0_2_z_6s r 4 h22)
    (cut0_4_z_us r 4 2 h31)
    (cut0_5_z_us r 4 0 h28)
    (cut0_7_z_5s r 4 h20)
    (cut0_6_z_7s r 4 h15)
    (cut5_2_z_6s r 0 h16)
    (cut5_4_z_us r 0 2 h30)
    (cut5_0_z_us r 0 4 h34)
    (cut5_7_z_us r 0 5 h24)
    (cut5_6_z_7s r 0 h8)
    (cut7_2_z_us r 5 6 h32)
    (cut7_4_z_us r 5 2 h29)
    (cut7_0_z_us r 5 4 h33)
    (cut7_5_z_us r 5 0 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_2_7_us r 6 h12)
    (cut6_4_7_us r 2 h9)
    (cut6_0_7_us r 4 h14)
    (cut6_5_7_us r 0 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed29996 (r : Model) : Yes (asgn r) (seeds 29996) :=
  moveClause r 29996 (sparseMask 0x970117014501aa01c003d003e2052b059905da05ec0625068506c006d0087308f608fd0957096e09fd0a7d0b813095309b30ff3199319d31a131a531b731f132b532ef3383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7139 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6650 r) rfl
  let h15 := neg h (eq6648 r) rfl
  let h16 := neg h (eq6571 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq164 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq489 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 0 5 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h15)
    (cut2_0_8_us r 4 h17)
    (cut2_5_8_us r 0 h13)
    (cut2_9_8_5s r h6)
    (cut2_8_z_9s r 8 h10)
    (cut4_2_z_8s r 2 h14)
    (cut4_0_z_us r 2 4 h25)
    (cut4_5_z_us r 2 0 h20)
    (cut4_9_z_5s r 2 h9)
    (cut4_8_z_9s r 2 h8)
    (cut0_2_z_8s r 4 h18)
    (cut0_4_z_us r 4 2 h23)
    (cut0_5_z_us r 4 0 h21)
    (cut0_9_z_5s r 4 h16)
    (cut0_8_z_9s r 4 h11)
    (cut5_2_z_8s r 0 h12)
    (cut5_4_z_us r 0 2 h22)
    (cut5_0_z_us r 0 4 h24)
    (cut5_9_z_us r 0 5 h19)
    (cut5_8_z_9s r 0 h7)
    (cut9_2_z_up r 5 8 h29)
    (cut9_4_z_up r 5 2 h31)
    (cut9_0_z_up r 5 4 h27)
    (cut9_5_z_up r 5 0 h33)
    (cut9_8_z_up r 5 9 h34)
    (cut8_2_9_up r 8 h28)
    (cut8_4_9_up r 2 h30)
    (cut8_0_9_up r 4 h26)
    (cut8_5_9_up r 0 h32)
    (cut8_9_z_up r 9 5 h35)

theorem seed29997 (r : Model) : Yes (asgn r) (seeds 29997) :=
  moveClause r 29997 (sparseMask 0x8b0117016d018f03a703bd052b05b105c7060f06af0703075b078107b5083d09fd0a7d0bc73071307730d930dd30e530e930f1312b3163316732bd32c532c7334133513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7121 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6794 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6593 r) rfl
  let h16 := neg h (eq6564 r) rfl
  let h17 := neg h (eq6560 r) rfl
  let h18 := neg h (eq6558 r) rfl
  let h19 := neg h (eq6554 r) rfl
  let h20 := neg h (eq6552 r) rfl
  let h21 := neg h (eq6503 r) rfl
  let h22 := neg h (eq6500 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq741 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq480 r) rfl
  let h32 := neg h (eq469 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 2 4 0 6 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h20)
    (cut2_0_5_us r 4 h21)
    (cut2_6_5_us r 0 h18)
    (cut2_7_5_6s r h6)
    (cut2_5_z_7s r 5 h14)
    (cut4_2_z_5s r 2 h19)
    (cut4_0_z_us r 2 4 h35)
    (cut4_6_z_us r 2 0 h25)
    (cut4_7_z_6s r 2 h12)
    (cut4_5_z_7s r 2 h11)
    (cut0_2_z_5s r 4 h22)
    (cut0_4_z_us r 4 2 h30)
    (cut0_6_z_us r 4 0 h26)
    (cut0_7_z_6s r 4 h15)
    (cut0_5_z_7s r 4 h17)
    (cut6_2_z_us r 0 5 h32)
    (cut6_4_z_us r 0 2 h29)
    (cut6_0_z_us r 0 4 h34)
    (cut6_7_z_us r 0 6 h23)
    (cut6_5_z_7s r 0 h7)
    (cut7_2_z_us r 6 5 h31)
    (cut7_4_z_us r 6 2 h28)
    (cut7_0_z_us r 6 4 h33)
    (cut7_6_z_us r 6 0 h24)
    (cut7_5_z_us r 6 7 h27)
    (cut5_2_7_us r 5 h13)
    (cut5_4_7_us r 2 h10)
    (cut5_0_7_us r 4 h16)
    (cut5_6_7_us r 0 h8)
    (cut5_7_z_6s r 7 h9)

theorem seed29998 (r : Model) : Yes (asgn r) (seeds 29998) :=
  moveClause r 29998 (sparseMask 0x970117016d01a603ce052b05b105d80703075b078e0879097509c709d009fd0a7d0bc73095309b31493199319d31a931ad31bf322532c332ff340d3671) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6650 r) rfl
  let h15 := neg h (eq6648 r) rfl
  let h16 := neg h (eq6608 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq184 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq749 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 0 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h15)
    (cut2_0_8_us r 4 h17)
    (cut2_6_8_us r 0 h13)
    (cut2_10_8_6s r h6)
    (cut2_8_z_10s r 8 h10)
    (cut4_2_z_8s r 2 h14)
    (cut4_0_z_us r 2 4 h25)
    (cut4_6_z_us r 2 0 h20)
    (cut4_10_z_6s r 2 h9)
    (cut4_8_z_10s r 2 h8)
    (cut0_2_z_8s r 4 h18)
    (cut0_4_z_us r 4 2 h23)
    (cut0_6_z_us r 4 0 h21)
    (cut0_10_z_6s r 4 h16)
    (cut0_8_z_10s r 4 h11)
    (cut6_2_z_8s r 0 h12)
    (cut6_4_z_us r 0 2 h22)
    (cut6_0_z_us r 0 4 h24)
    (cut6_10_z_us r 0 6 h19)
    (cut6_8_z_10s r 0 h7)
    (cut10_2_z_up r 6 8)
    (cut10_4_z_up r 6 2)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut8_2_10_up r 8 h27)
    (cut8_4_10_up r 2 h28)
    (cut8_0_10_up r 4 h26)
    (cut8_6_10_up r 0 h29)
    (cut8_10_z_up r 10 6 h30)

theorem seed29999 (r : Model) : Yes (asgn r) (seeds 29999) :=
  moveClause r 29999 (sparseMask 0x970117018f01aa01c003d003e2052b05c705da05ec07cb081b084a0856087308ee08f609050969096e09fd0a7d0c0b3095309b317d3199319d31b131b531b731f132cf32ef3767) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6521 r) rfl
  let h17 := neg h (eq6518 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq498 r) rfl
  let h29 := pos h (eq750 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 0 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_0_8_us r 4 h16)
    (cut2_7_8_us r 0 h12)
    (cut2_9_8_7s r h6)
    (cut2_8_z_9s r 8 h9)
    (cut4_2_z_8s r 2 h13)
    (cut4_0_z_us r 2 4 h24)
    (cut4_7_z_us r 2 0 h19)
    (cut4_9_z_7s r 2 h8)
    (cut4_8_z_9s r 2 h7)
    (cut0_2_z_8s r 4 h17)
    (cut0_4_z_us r 4 2 h22)
    (cut0_7_z_us r 4 0 h20)
    (cut0_9_z_7s r 4 h15)
    (cut0_8_z_9s r 4 h10)
    (cut7_2_z_8s r 0 h11)
    (cut7_4_z_us r 0 2 h21)
    (cut7_0_z_us r 0 4 h23)
    (cut7_9_z_us r 0 7 h18)
    (cut7_8_z_9p r 0 h33)
    (cut9_2_z_up r 7 8 h28)
    (cut9_4_z_up r 7 2 h30)
    (cut9_0_z_up r 7 4 h26)
    (cut9_7_z_up r 7 0 h32)
    (cut9_8_z_up r 7 9 h34)
    (cut8_2_9_up r 8 h27)
    (cut8_4_9_up r 2 h29)
    (cut8_0_9_up r 4 h25)
    (cut8_7_9_up r 0 h31)
    (cut8_9_z_up r 9 7 h35)

theorem seed30000 (r : Model) : Yes (asgn r) (seeds 30000) :=
  moveClause r 30000 (sparseMask 0x970117018f01a603ce052b05c705d807cb081b0848087908ec097909cd09d009fd0a7d0c0b3095309b31873199319d31b131b531bf322532d132ff3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6521 r) rfl
  let h17 := neg h (eq6518 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  let h25 := pos h (eq212 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 0 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_0_8_us r 4 h16)
    (cut2_7_8_us r 0 h12)
    (cut2_10_8_7s r h6)
    (cut2_8_z_10s r 8 h9)
    (cut4_2_z_8s r 2 h13)
    (cut4_0_z_us r 2 4 h24)
    (cut4_7_z_us r 2 0 h19)
    (cut4_10_z_7s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut0_2_z_8s r 4 h17)
    (cut0_4_z_us r 4 2 h22)
    (cut0_7_z_us r 4 0 h20)
    (cut0_10_z_7s r 4 h15)
    (cut0_8_z_10s r 4 h10)
    (cut7_2_z_8s r 0 h11)
    (cut7_4_z_us r 0 2 h21)
    (cut7_0_z_us r 0 4 h23)
    (cut7_10_z_us r 0 7 h18)
    (cut7_8_z_10p r 0 h29)
    (cut10_2_z_up r 7 8)
    (cut10_4_z_up r 7 2)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)
    (cut10_8_z_up r 7 10)
    (cut8_2_10_up r 8 h26)
    (cut8_4_10_up r 2 h27)
    (cut8_0_10_up r 4 h25)
    (cut8_7_10_up r 0 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed30001 (r : Model) : Yes (asgn r) (seeds 30001) :=
  moveClause r 30001 (sparseMask 0x9f011701ab03ba03ce052b05db07bb084b087d08c508ef097909cc09d009fd0a7d0c4d30ad30b3317131793187318b32053209322532d132db32dd3853) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7509 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6628 r) rfl
  let h17 := neg h (eq6533 r) rfl
  let h18 := neg h (eq6530 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq1063 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq663 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq478 r) rfl
  let h28 := pos h (eq488 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 0 8 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_10_us r 2 h12)
    (cut2_0_10_us r 4 h17)
    (cut2_8_10_us r 0 h10)
    (cut2_7_10_8s r h6)
    (cut2_10_z_7s r 10 h13)
    (cut4_2_z_10s r 2 h11)
    (cut4_0_z_us r 2 4 h26)
    (cut4_8_z_us r 2 0 h20)
    (cut4_7_z_8s r 2 h8)
    (cut4_10_z_7s r 2 h9)
    (cut0_2_z_10s r 4 h18)
    (cut0_4_z_us r 4 2 h24)
    (cut0_8_z_us r 4 0 h21)
    (cut0_7_z_8s r 4 h16)
    (cut0_10_z_7s r 4 h14)
    (cut8_2_z_10p r 0 h28)
    (cut8_4_z_us r 0 2 h23)
    (cut8_0_z_us r 0 4 h25)
    (cut8_7_z_us r 0 8 h22)
    (cut8_10_z_up r 0 7 h30)
    (cut7_2_8_10p r h27)
    (cut7_4_8_us r 2 h7)
    (cut7_0_8_us r 4 h15)
    (cut7_8_z_us r 8 0 h19)
    (cut7_10_8_up r 7 h29)
    (cut10_2_z_up r 7 10)
    (cut10_4_z_up r 7 2)
    (cut10_0_z_up r 7 4)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)

theorem seed30002 (r : Model) : Yes (asgn r) (seeds 30002) :=
  moveClause r 30002 (sparseMask 0x97011701ab01c003bc03d103e2052b05db05ec07c1084a0856086d08ee08f60913094b0969096e09fd0a7d0c8d3095309b31733177317b31833199319d31bd32cd32eb32ed383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq479 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 0 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_8_us r 2 h12)
    (cut2_0_8_us r 4 h17)
    (cut2_9_8_us r 0 h10)
    (cut2_7_8_9s r h6)
    (cut2_8_z_7s r 8 h15)
    (cut4_2_z_8s r 2 h11)
    (cut4_0_z_us r 2 4 h26)
    (cut4_9_z_us r 2 0 h20)
    (cut4_7_z_9s r 2 h8)
    (cut4_8_z_7s r 2 h9)
    (cut0_2_z_8s r 4 h18)
    (cut0_4_z_us r 4 2 h23)
    (cut0_9_z_us r 4 0 h21)
    (cut0_7_z_9s r 4 h14)
    (cut0_8_z_7s r 4 h16)
    (cut9_2_z_up r 0 8 h29)
    (cut9_4_z_up r 0 2 h30)
    (cut9_0_z_up r 0 4 h27)
    (cut9_7_z_up r 0 9 h32)
    (cut9_8_z_up r 0 7 h34)
    (cut7_2_9_8p r h28)
    (cut7_4_9_us r 2 h7)
    (cut7_0_9_us r 4 h13)
    (cut7_9_z_us r 9 0 h19)
    (cut7_8_9_up r 7 h33)
    (cut8_2_z_us r 7 8 h24)
    (cut8_4_z_us r 7 2 h22)
    (cut8_0_z_us r 7 4 h25)
    (cut8_9_z_up r 7 0 h35)
    (cut8_7_z_9p r 7 h31)

theorem seed30003 (r : Model) : Yes (asgn r) (seeds 30003) :=
  moveClause r 30003 (sparseMask 0x97011701a601c003ce03e2052b05d805ec08790913094b098109fd0a7d0c8d3095309b3199319d31bd31bf31f5322532f132ff3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7500 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6521 r) rfl
  let h16 := neg h (eq6518 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq212 r) rfl
  let h22 := pos h (eq225 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq759 r) rfl
  sixTest r.q 2 4 0 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h14)
    (cut2_0_8_us r 4 h15)
    (cut2_9_8_us r 0 h12)
    (cut2_10_8_9s r h6)
    (cut2_8_z_10s r 8 h9)
    (cut4_2_z_8s r 2 h13)
    (cut4_0_z_us r 2 4 h20)
    (cut4_9_z_us r 2 0 h17)
    (cut4_10_z_9s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut0_2_z_8s r 4 h16)
    (cut0_4_z_us r 4 2 h19)
    (cut0_9_z_us r 4 0 h18)
    (cut0_10_z_9s r 4 h10)
    (cut0_8_z_10s r 4 h11)
    (cut9_2_z_up r 0 8 h24)
    (cut9_4_z_up r 0 2 h26)
    (cut9_0_z_up r 0 4 h22)
    (cut9_10_z_up r 0 9)
    (cut9_8_z_10p r 0)
    (cut10_2_z_up r 9 8)
    (cut10_4_z_up r 9 2)
    (cut10_0_z_up r 9 4)
    (cut10_9_z_up r 9 0)
    (cut10_8_z_up r 9 10)
    (cut8_2_10_up r 8 h23)
    (cut8_4_10_up r 2 h25)
    (cut8_0_10_up r 4 h21)
    (cut8_9_10_up r 0)
    (cut8_10_z_9p r 10)

theorem seed30004 (r : Model) : Yes (asgn r) (seeds 30004) :=
  moveClause r 30004 (sparseMask 0x97011701ab03ba03d1052b05db07c70848086d08ec098509b509cd09d009fd0a7d0ccb3095309b317331773185318d3199319d31c532cd32fb32fd3853) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1080 r) rfl
  let h6 := neg h (eq7509 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6521 r) rfl
  let h18 := neg h (eq6518 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq490 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq478 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 0 10 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_8_us r 2 h12)
    (cut2_0_8_us r 4 h17)
    (cut2_10_8_us r 0 h10)
    (cut2_7_8_10s r h6)
    (cut2_8_z_7s r 8 h15)
    (cut4_2_z_8s r 2 h11)
    (cut4_0_z_us r 2 4 h26)
    (cut4_10_z_us r 2 0 h20)
    (cut4_7_z_10s r 2 h8)
    (cut4_8_z_7s r 2 h9)
    (cut0_2_z_8s r 4 h18)
    (cut0_4_z_us r 4 2 h23)
    (cut0_10_z_us r 4 0 h21)
    (cut0_7_z_10s r 4 h14)
    (cut0_8_z_7s r 4 h16)
    (cut10_2_z_up r 0 8)
    (cut10_4_z_up r 0 2)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_8_z_up r 0 7)
    (cut7_2_10_8p r h27)
    (cut7_4_10_us r 2 h7)
    (cut7_0_10_us r 4 h13)
    (cut7_10_z_us r 10 0 h19)
    (cut7_8_10_up r 7 h29)
    (cut8_2_z_us r 7 8 h24)
    (cut8_4_z_us r 7 2 h22)
    (cut8_0_z_us r 7 4 h25)
    (cut8_10_z_up r 7 0 h30)
    (cut8_7_z_10p r 7 h28)

theorem seed30005 (r : Model) : Yes (asgn r) (seeds 30005) :=
  moveClause r 30005 (sparseMask 0x9b011701c003b803e2052b05ec07c709050966098509b509cd09fd0a7d0ccb30a130a7317d31813185318d31d131d531f932cf32fb32fd38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7567 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq6634 r) rfl
  let h17 := neg h (eq6527 r) rfl
  let h18 := neg h (eq6524 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq477 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 4 0 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_9_us r 2 h12)
    (cut2_0_9_us r 4 h17)
    (cut2_10_9_us r 0 h10)
    (cut2_7_9_10s r h6)
    (cut2_9_z_7s r 9 h15)
    (cut4_2_z_9s r 2 h11)
    (cut4_0_z_us r 2 4 h23)
    (cut4_10_z_us r 2 0 h20)
    (cut4_7_z_10s r 2 h8)
    (cut4_9_z_7s r 2 h9)
    (cut0_2_z_9s r 4 h18)
    (cut0_4_z_us r 4 2 h22)
    (cut0_10_z_us r 4 0 h21)
    (cut0_7_z_10s r 4 h14)
    (cut0_9_z_7s r 4 h16)
    (cut10_2_z_up r 0 9)
    (cut10_4_z_up r 0 2)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut7_2_10_9p r h25)
    (cut7_4_10_us r 2 h7)
    (cut7_0_10_us r 4 h13)
    (cut7_10_z_us r 10 0 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_2_z_up r 7 9 h26)
    (cut9_4_z_up r 7 2 h27)
    (cut9_0_z_up r 7 4 h24)
    (cut9_10_z_up r 7 0)
    (cut9_7_z_10p r 7)

theorem seed30006 (r : Model) : Yes (asgn r) (seeds 30006) :=
  moveClause r 30006 (sparseMask 0x8b0267029903a7054705b106210719075b097509c70a2b0a7d0b2530d930dd30e5314b320b320d320f3211322b322d32c332f332f5334d338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6722 r) rfl
  let h14 := neg h (eq6721 r) rfl
  let h15 := neg h (eq6708 r) rfl
  let h16 := neg h (eq6707 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6705 r) rfl
  let h19 := neg h (eq6609 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq943 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq730 r) rfl
  let h27 := neg h (eq677 r) rfl
  let h28 := neg h (eq469 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq309 r) rfl
  sixTest r.q 2 4 1 6 10 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_1_5_us r 4 h13)
    (cut2_6_5_us r 1 h20)
    (cut2_10_5_6s r h6)
    (cut2_5_z_10s r 5 h17)
    (cut4_2_z_5s r 2 h21)
    (cut4_1_z_us r 2 4 h30)
    (cut4_6_z_us r 2 1 h24)
    (cut4_10_z_6s r 2 h12)
    (cut4_5_z_10s r 2 h11)
    (cut1_2_z_5s r 4 h14)
    (cut1_4_z_us r 4 2 h27)
    (cut1_6_z_us r 4 1 h25)
    (cut1_10_z_6s r 4 h19)
    (cut1_5_z_10s r 4 h18)
    (cut6_2_z_us r 1 5 h28)
    (cut6_4_z_us r 1 2 h26)
    (cut6_1_z_us r 1 4 h29)
    (cut6_10_z_us r 1 6 h23)
    (cut6_5_z_10s r 1 h7)
    (cut10_2_z_up r 6 5)
    (cut10_4_z_up r 6 2)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)
    (cut10_5_z_up r 6 10)
    (cut5_2_10_us r 5 h15)
    (cut5_4_10_us r 2 h10)
    (cut5_1_10_us r 4 h16)
    (cut5_6_10_us r 1 h8)
    (cut5_10_z_6s r 10 h9)

theorem seed30007 (r : Model) : Yes (asgn r) (seeds 30007) :=
  moveClause r 30007 (sparseMask 0x9302670299054705b10719075b07c7097509c709cd0a2b0a7d0b25314b315b315f316b316f321b321d321f32213251325332c332fb32fd34073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6741 r) rfl
  let h13 := neg h (eq6740 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6714 r) rfl
  let h17 := neg h (eq6713 r) rfl
  let h18 := neg h (eq6627 r) rfl
  let h19 := neg h (eq6625 r) rfl
  let h20 := neg h (eq6619 r) rfl
  let h21 := neg h (eq6617 r) rfl
  let h22 := neg h (eq6609 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq910 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq677 r) rfl
  let h29 := neg h (eq334 r) rfl
  let h30 := neg h (eq309 r) rfl
  sixTest r.q 2 4 1 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h21)
    (cut2_1_7_us r 4 h12)
    (cut2_6_7_us r 1 h19)
    (cut2_10_7_6s r h6)
    (cut2_7_z_10s r 7 h16)
    (cut4_2_z_7s r 2 h20)
    (cut4_1_z_us r 2 4 h30)
    (cut4_6_z_us r 2 1 h25)
    (cut4_10_z_6s r 2 h11)
    (cut4_7_z_10s r 2 h10)
    (cut1_2_z_7s r 4 h13)
    (cut1_4_z_us r 4 2 h28)
    (cut1_6_z_us r 4 1 h26)
    (cut1_10_z_6s r 4 h22)
    (cut1_7_z_10s r 4 h17)
    (cut6_2_z_7s r 1 h18)
    (cut6_4_z_us r 1 2 h27)
    (cut6_1_z_us r 1 4 h29)
    (cut6_10_z_us r 1 6 h24)
    (cut6_7_z_10s r 1 h8)
    (cut10_2_z_up r 6 7)
    (cut10_4_z_up r 6 2)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut7_2_10_us r 7 h14)
    (cut7_4_10_us r 2 h9)
    (cut7_1_10_us r 4 h15)
    (cut7_6_10_us r 1 h7)
    (cut7_10_z_us r 10 6 h23)

theorem seed30008 (r : Model) : Yes (asgn r) (seeds 30008) :=
  moveClause r 30008 (sparseMask 0x9b026702c302d403bc03d003e2054705db05ec07bb084b0856088f08c508ef08f609050968096e0a410a7d0b25317f318131af31b331d131d531f1327f328132cf32db32dd383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6692 r) rfl
  let h13 := neg h (eq6678 r) rfl
  let h14 := neg h (eq6676 r) rfl
  let h15 := neg h (eq6661 r) rfl
  let h16 := neg h (eq6659 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6635 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1097 r) rfl
  let h22 := neg h (eq1063 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq677 r) rfl
  let h25 := neg h (eq355 r) rfl
  let h26 := neg h (eq309 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq479 r) rfl
  let h29 := pos h (eq489 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 1 8 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_9_us r 2 h14)
    (cut2_1_9_us r 4 h10)
    (cut2_8_9_us r 1 h12)
    (cut2_7_9_8s r h6)
    (cut2_9_z_7s r 9 h17)
    (cut4_2_z_9s r 2 h13)
    (cut4_1_z_us r 2 4 h26)
    (cut4_8_z_us r 2 1 h20)
    (cut4_7_z_8s r 2 h8)
    (cut4_9_z_7s r 2 h9)
    (cut1_2_z_9s r 4 h11)
    (cut1_4_z_us r 4 2 h24)
    (cut1_8_z_us r 4 1 h21)
    (cut1_7_z_8s r 4 h16)
    (cut1_9_z_7s r 4 h18)
    (cut8_2_z_9p r 1 h29)
    (cut8_4_z_us r 1 2 h23)
    (cut8_1_z_us r 1 4 h25)
    (cut8_7_z_us r 1 8 h22)
    (cut8_9_z_up r 1 7 h35)
    (cut7_2_8_9p r h28)
    (cut7_4_8_us r 2 h7)
    (cut7_1_8_us r 4 h15)
    (cut7_8_z_us r 8 1 h19)
    (cut7_9_8_up r 7 h34)
    (cut9_2_z_up r 7 9 h30)
    (cut9_4_z_up r 7 2 h31)
    (cut9_1_z_up r 7 4 h27)
    (cut9_8_z_up r 7 1 h33)
    (cut9_7_z_up r 7 8 h32)

theorem seed30009 (r : Model) : Yes (asgn r) (seeds 30009) :=
  moveClause r 30009 (sparseMask 0x9f026702d403b8054705ec07c108560921094b0969097909ca0a490a7d0b253189318b31e731eb3205320932293297329932d132eb32ed38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7567 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6776 r) rfl
  let h11 := neg h (eq6775 r) rfl
  let h12 := neg h (eq6720 r) rfl
  let h13 := neg h (eq6704 r) rfl
  let h14 := neg h (eq6702 r) rfl
  let h15 := neg h (eq6689 r) rfl
  let h16 := neg h (eq6687 r) rfl
  let h17 := neg h (eq6641 r) rfl
  let h18 := neg h (eq6640 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1170 r) rfl
  let h22 := neg h (eq677 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq477 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 2 4 1 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_10_us r 2 h14)
    (cut2_1_10_us r 4 h10)
    (cut2_9_10_us r 1 h12)
    (cut2_7_10_9s r h6)
    (cut2_10_z_7s r 10 h17)
    (cut4_2_z_10s r 2 h13)
    (cut4_1_z_us r 2 4 h23)
    (cut4_9_z_us r 2 1 h20)
    (cut4_7_z_9s r 2 h8)
    (cut4_10_z_7s r 2 h9)
    (cut1_2_z_10s r 4 h11)
    (cut1_4_z_us r 4 2 h22)
    (cut1_9_z_us r 4 1 h21)
    (cut1_7_z_9s r 4 h16)
    (cut1_10_z_7s r 4 h18)
    (cut9_2_z_10p r 1)
    (cut9_4_z_up r 1 2 h26)
    (cut9_1_z_up r 1 4 h24)
    (cut9_7_z_up r 1 9 h27)
    (cut9_10_z_up r 1 7)
    (cut7_2_9_10p r h25)
    (cut7_4_9_us r 2 h7)
    (cut7_1_9_us r 4 h15)
    (cut7_9_z_us r 9 1 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_2_z_up r 7 10)
    (cut10_4_z_up r 7 2)
    (cut10_1_z_up r 7 4)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)

theorem seed30010 (r : Model) : Yes (asgn r) (seeds 30010) :=
  moveClause r 30010 (sparseMask 0x9f026702c202d4054705da05ec087308f60921094b096e097d0a490a7d0b2531c331c531ef3205320932293297329932e132ef38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq1216 r) rfl
  let h6 := neg h (eq7568 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6776 r) rfl
  let h10 := neg h (eq6775 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6670 r) rfl
  let h16 := neg h (eq6669 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 1 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_10_us r 2 h13)
    (cut2_1_10_us r 4 h9)
    (cut2_9_10_us r 1 h11)
    (cut2_8_10_9s r h6)
    (cut2_10_z_8s r 10 h15)
    (cut4_2_z_10s r 2 h12)
    (cut4_1_z_us r 2 4 h20)
    (cut4_9_z_us r 2 1 h17)
    (cut4_8_z_9s r 2 h7)
    (cut4_10_z_8s r 2 h8)
    (cut1_2_z_10s r 4 h10)
    (cut1_4_z_us r 4 2 h19)
    (cut1_9_z_us r 4 1 h18)
    (cut1_8_z_9s r 4 h14)
    (cut1_10_z_8s r 4 h16)
    (cut9_2_z_10p r 1)
    (cut9_4_z_up r 1 2 h24)
    (cut9_1_z_up r 1 4 h22)
    (cut9_8_z_up r 1 9 h25)
    (cut9_10_z_up r 1 8)
    (cut8_2_9_10p r )
    (cut8_4_9_up r 2 h23)
    (cut8_1_9_up r 4 h21)
    (cut8_9_z_up r 9 1 h26)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_1_z_up r 8 4)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)

theorem seed30011 (r : Model) : Yes (asgn r) (seeds 30011) :=
  moveClause r 30011 (sparseMask 0x9b026702d403b803e2054705ec07c709050966099109b509cd0a4d0a7d0b25317f318131d131d531f9321b321f327f328132cf32fb32fd38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq1156 r) rfl
  let h6 := neg h (eq7567 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := neg h (eq6764 r) rfl
  let h11 := neg h (eq6763 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq6678 r) rfl
  let h16 := neg h (eq6676 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6635 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq677 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq477 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 4 1 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut2_4_9_us r 2 h16)
    (cut2_1_9_us r 4 h10)
    (cut2_10_9_us r 1 h14)
    (cut2_7_9_10s r h6)
    (cut2_9_z_7s r 9 h17)
    (cut4_2_z_9s r 2 h15)
    (cut4_1_z_us r 2 4 h23)
    (cut4_10_z_us r 2 1 h20)
    (cut4_7_z_10s r 2 h8)
    (cut4_9_z_7s r 2 h9)
    (cut1_2_z_9s r 4 h11)
    (cut1_4_z_us r 4 2 h22)
    (cut1_10_z_us r 4 1 h21)
    (cut1_7_z_10s r 4 h13)
    (cut1_9_z_7s r 4 h18)
    (cut10_2_z_up r 1 9)
    (cut10_4_z_up r 1 2)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut7_2_10_9p r h25)
    (cut7_4_10_us r 2 h7)
    (cut7_1_10_us r 4 h12)
    (cut7_10_z_us r 10 1 h19)
    (cut7_9_10_up r 7 h28)
    (cut9_2_z_up r 7 9 h26)
    (cut9_4_z_up r 7 2 h27)
    (cut9_1_z_up r 7 4 h24)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)

theorem seed30012 (r : Model) : Yes (asgn r) (seeds 30012) :=
  moveClause r 30012 (sparseMask 0x9303e2047d049704ea057f059905ec066d068506d007c1085608fd095709690a7d0aed0b4131533157315b315f3163316731e931ed3239328f329132b532eb32ed337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7131 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6771 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6690 r) rfl
  let h16 := neg h (eq6688 r) rfl
  let h17 := neg h (eq6623 r) rfl
  let h18 := neg h (eq6621 r) rfl
  let h19 := neg h (eq6619 r) rfl
  let h20 := neg h (eq6617 r) rfl
  let h21 := neg h (eq6615 r) rfl
  let h22 := neg h (eq6613 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq836 r) rfl
  let h26 := neg h (eq824 r) rfl
  let h27 := neg h (eq718 r) rfl
  let h28 := neg h (eq705 r) rfl
  let h29 := neg h (eq589 r) rfl
  let h30 := neg h (eq576 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 4 3 5 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h20)
    (cut2_3_7_us r 4 h22)
    (cut2_5_7_us r 3 h18)
    (cut2_9_7_5s r h6)
    (cut2_7_z_9s r 7 h16)
    (cut4_2_z_7s r 2 h19)
    (cut4_3_z_us r 2 4 h30)
    (cut4_5_z_us r 2 3 h25)
    (cut4_9_z_5s r 2 h11)
    (cut4_7_z_9s r 2 h10)
    (cut3_2_z_7s r 4 h21)
    (cut3_4_z_us r 4 2 h28)
    (cut3_5_z_us r 4 3 h26)
    (cut3_9_z_5s r 4 h14)
    (cut3_7_z_9s r 4 h13)
    (cut5_2_z_7s r 3 h17)
    (cut5_4_z_us r 3 2 h27)
    (cut5_3_z_us r 3 4 h29)
    (cut5_9_z_us r 3 5 h24)
    (cut5_7_z_9s r 3 h8)
    (cut9_2_z_up r 5 7 h31)
    (cut9_4_z_up r 5 2 h33)
    (cut9_3_z_up r 5 4 h32)
    (cut9_5_z_up r 5 3 h34)
    (cut9_7_z_up r 5 9 h35)
    (cut7_2_9_us r 7 h15)
    (cut7_4_9_us r 2 h9)
    (cut7_3_9_us r 4 h12)
    (cut7_5_9_us r 3 h7)
    (cut7_9_z_us r 9 5 h23)

theorem seed30013 (r : Model) : Yes (asgn r) (seeds 30013) :=
  moveClause r 30013 (sparseMask 0x9703d003e2047d049704d804ea057f059905da05ec066d068506c006d0087308f608fd0957096e0a7d0aed0b41319131953199319d31a131a531f13239329332b532ef3383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7139 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6692 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6650 r) rfl
  let h16 := neg h (eq6648 r) rfl
  let h17 := neg h (eq6646 r) rfl
  let h18 := neg h (eq6644 r) rfl
  let h19 := neg h (eq1197 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq718 r) rfl
  let h23 := neg h (eq705 r) rfl
  let h24 := neg h (eq589 r) rfl
  let h25 := neg h (eq576 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 3 5 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h16)
    (cut2_3_8_us r 4 h18)
    (cut2_5_8_us r 3 h14)
    (cut2_9_8_5s r h6)
    (cut2_8_z_9s r 8 h12)
    (cut4_2_z_8s r 2 h15)
    (cut4_3_z_us r 2 4 h25)
    (cut4_5_z_us r 2 3 h20)
    (cut4_9_z_5s r 2 h9)
    (cut4_8_z_9s r 2 h8)
    (cut3_2_z_8s r 4 h17)
    (cut3_4_z_us r 4 2 h23)
    (cut3_5_z_us r 4 3 h21)
    (cut3_9_z_5s r 4 h11)
    (cut3_8_z_9s r 4 h10)
    (cut5_2_z_8s r 3 h13)
    (cut5_4_z_us r 3 2 h22)
    (cut5_3_z_us r 3 4 h24)
    (cut5_9_z_us r 3 5 h19)
    (cut5_8_z_9s r 3 h7)
    (cut9_2_z_up r 5 8 h27)
    (cut9_4_z_up r 5 2 h31)
    (cut9_3_z_up r 5 4 h29)
    (cut9_5_z_up r 5 3 h33)
    (cut9_8_z_up r 5 9 h34)
    (cut8_2_9_up r 8 h26)
    (cut8_4_9_up r 2 h30)
    (cut8_3_9_up r 4 h28)
    (cut8_5_9_up r 3 h32)
    (cut8_9_z_up r 9 5 h35)

theorem seed30014 (r : Model) : Yes (asgn r) (seeds 30014) :=
  moveClause r 30014 (sparseMask 0x9703ce047d04c504d6057f05c705d80807081b0848087908ec097909cd09d00a7d0b030b41319131953199319d31b131b53225326532ab32d132ff3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7392 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6650 r) rfl
  let h15 := neg h (eq6648 r) rfl
  let h16 := neg h (eq6646 r) rfl
  let h17 := neg h (eq6644 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq705 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq576 r) rfl
  let h25 := pos h (eq488 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 3 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h15)
    (cut2_3_8_us r 4 h17)
    (cut2_7_8_us r 3 h13)
    (cut2_10_8_7s r h6)
    (cut2_8_z_10s r 8 h11)
    (cut4_2_z_8s r 2 h14)
    (cut4_3_z_us r 2 4 h24)
    (cut4_7_z_us r 2 3 h19)
    (cut4_10_z_7s r 2 h8)
    (cut4_8_z_10s r 2 h7)
    (cut3_2_z_8s r 4 h16)
    (cut3_4_z_us r 4 2 h22)
    (cut3_7_z_us r 4 3 h20)
    (cut3_10_z_7s r 4 h10)
    (cut3_8_z_10s r 4 h9)
    (cut7_2_z_8s r 3 h12)
    (cut7_4_z_us r 3 2 h21)
    (cut7_3_z_us r 3 4 h23)
    (cut7_10_z_us r 3 7 h18)
    (cut7_8_z_10p r 3 h29)
    (cut10_2_z_up r 7 8)
    (cut10_4_z_up r 7 2)
    (cut10_3_z_up r 7 4)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_2_10_up r 8 h25)
    (cut8_4_10_up r 2 h27)
    (cut8_3_10_up r 4 h26)
    (cut8_7_10_up r 3 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed30015 (r : Model) : Yes (asgn r) (seeds 30015) :=
  moveClause r 30015 (sparseMask 0x8f01df02810599063d068506ff09b509bf09c70a4d0a7d0b4d30d730db310b311b311f31233127314d32153217321932f732f9338b338d34df34e1353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq7068 r) rfl
  let h8 := neg h (eq7067 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6824 r) rfl
  let h12 := neg h (eq6823 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6711 r) rfl
  let h15 := neg h (eq6710 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq6587 r) rfl
  let h20 := neg h (eq6585 r) rfl
  let h21 := neg h (eq6577 r) rfl
  let h22 := neg h (eq6553 r) rfl
  let h23 := neg h (eq6551 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq1249 r) rfl
  let h26 := neg h (eq1244 r) rfl
  let h27 := neg h (eq836 r) rfl
  let h28 := neg h (eq800 r) rfl
  let h29 := neg h (eq718 r) rfl
  let h30 := neg h (eq322 r) rfl
  sixTest r.q 2 4 5 1 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h20)
    (cut2_5_6_us r 4 h18)
    (cut2_1_6_5s r h7)
    (cut2_10_6_us r 1 h16)
    (cut2_6_z_10s r 6 h15)
    (cut4_2_z_6s r 2 h19)
    (cut4_5_z_us r 2 4 h27)
    (cut4_1_z_5s r 2 h22)
    (cut4_10_z_us r 2 1 h26)
    (cut4_6_z_10s r 2 h12)
    (cut5_2_z_6s r 4 h17)
    (cut5_4_z_us r 4 2 h29)
    (cut5_1_z_us r 4 5 h30)
    (cut5_10_z_us r 4 1 h25)
    (cut5_6_z_10s r 4 h10)
    (cut1_2_5_6s r h8)
    (cut1_4_5_us r 2 h23)
    (cut1_5_z_us r 5 4 h28)
    (cut1_10_5_us r 1 h21)
    (cut1_6_5_10s r h6)
    (cut10_2_z_up r 1 6)
    (cut10_4_z_up r 1 2)
    (cut10_5_z_up r 1 4)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut6_2_10_us r 6 h13)
    (cut6_4_10_us r 2 h11)
    (cut6_5_10_us r 4 h9)
    (cut6_1_10_us r 5 h14)
    (cut6_10_z_us r 10 1 h24)

theorem seed30016 (r : Model) : Yes (asgn r) (seeds 30016) :=
  moveClause r 30016 (sparseMask 0x8f03d10401049704d9059905db066d068506c106f3079108c508d508e30a7d0b0b0b4d311b311f31233127313931a931ad322f32313237327532d732d9336333653543354535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7171 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq6724 r) rfl
  let h16 := neg h (eq6723 r) rfl
  let h17 := neg h (eq6658 r) rfl
  let h18 := neg h (eq6656 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6591 r) rfl
  let h21 := neg h (eq6589 r) rfl
  let h22 := neg h (eq6587 r) rfl
  let h23 := neg h (eq6585 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1132 r) rfl
  let h26 := neg h (eq1124 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq866 r) rfl
  let h29 := neg h (eq836 r) rfl
  let h30 := neg h (eq824 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq718 r) rfl
  let h33 := neg h (eq622 r) rfl
  let h34 := neg h (eq589 r) rfl
  let h35 := neg h (eq490 r) rfl
  sixTest r.q 2 4 5 3 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h23)
    (cut2_5_6_us r 4 h21)
    (cut2_3_6_5s r h8)
    (cut2_8_6_us r 3 h19)
    (cut2_6_z_8s r 6 h18)
    (cut4_2_z_6s r 2 h22)
    (cut4_5_z_us r 2 4 h29)
    (cut4_3_z_5s r 2 h15)
    (cut4_8_z_us r 2 3 h26)
    (cut4_6_z_8s r 2 h12)
    (cut5_2_z_6s r 4 h20)
    (cut5_4_z_us r 4 2 h32)
    (cut5_3_z_us r 4 5 h34)
    (cut5_8_z_us r 4 3 h25)
    (cut5_6_z_8s r 4 h10)
    (cut3_2_5_6s r h7)
    (cut3_4_5_us r 2 h16)
    (cut3_5_z_us r 5 4 h30)
    (cut3_8_5_us r 3 h14)
    (cut3_6_5_8s r h6)
    (cut8_2_z_us r 3 6 h35)
    (cut8_4_z_us r 3 2 h31)
    (cut8_5_z_us r 3 4 h28)
    (cut8_3_z_us r 3 5 h33)
    (cut8_6_z_us r 3 8 h27)
    (cut6_2_8_us r 6 h17)
    (cut6_4_8_us r 2 h11)
    (cut6_5_8_us r 4 h9)
    (cut6_3_8_us r 5 h13)
    (cut6_8_z_us r 8 3 h24)

theorem seed30017 (r : Model) : Yes (asgn r) (seeds 30017) :=
  moveClause r 30017 (sparseMask 0x9301e5029905b10719075b07c709b509c709cd0a4d0a7d0b593119311d314b315b315f316b316f318b321d321f322132fb32fd3407340935f735f93649) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7248 r) rfl
  let h7 := neg h (eq7208 r) rfl
  let h8 := neg h (eq7207 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6825 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6619 r) rfl
  let h20 := neg h (eq6617 r) rfl
  let h21 := neg h (eq6609 r) rfl
  let h22 := neg h (eq6586 r) rfl
  let h23 := neg h (eq6584 r) rfl
  let h24 := neg h (eq1256 r) rfl
  let h25 := neg h (eq1253 r) rfl
  let h26 := neg h (eq1244 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq910 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq334 r) rfl
  sixTest r.q 2 4 6 1 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h20)
    (cut2_6_7_us r 4 h18)
    (cut2_1_7_6s r h7)
    (cut2_10_7_us r 1 h16)
    (cut2_7_z_10s r 7 h15)
    (cut4_2_z_7s r 2 h19)
    (cut4_6_z_us r 2 4 h27)
    (cut4_1_z_6s r 2 h22)
    (cut4_10_z_us r 2 1 h26)
    (cut4_7_z_10s r 2 h12)
    (cut6_2_z_7s r 4 h17)
    (cut6_4_z_us r 4 2 h29)
    (cut6_1_z_us r 4 6 h30)
    (cut6_10_z_us r 4 1 h25)
    (cut6_7_z_10s r 4 h10)
    (cut1_2_6_7s r h8)
    (cut1_4_6_us r 2 h23)
    (cut1_6_z_us r 6 4 h28)
    (cut1_10_6_us r 1 h21)
    (cut1_7_6_10s r h6)
    (cut10_2_z_up r 1 7)
    (cut10_4_z_up r 1 2)
    (cut10_6_z_up r 1 4)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut7_2_10_us r 7 h13)
    (cut7_4_10_us r 2 h11)
    (cut7_6_10_us r 4 h9)
    (cut7_1_10_us r 6 h14)
    (cut7_10_z_us r 10 1 h24)

theorem seed30018 (r : Model) : Yes (asgn r) (seeds 30018) :=
  moveClause r 30018 (sparseMask 0x9701eb02af02c003ce05c705d807df081b0848087908ec09b509cd09d00a4d0a7d0b633159315d31893199319d31b131b531c5322532ff370f37113753) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7381 r) rfl
  let h7 := neg h (eq7348 r) rfl
  let h8 := neg h (eq7347 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6650 r) rfl
  let h15 := neg h (eq6648 r) rfl
  let h16 := neg h (eq6640 r) rfl
  let h17 := neg h (eq6618 r) rfl
  let h18 := neg h (eq6616 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1039 r) rfl
  let h22 := neg h (eq1009 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq345 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 7 1 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h15)
    (cut2_7_8_us r 4 h13)
    (cut2_1_8_7s r h7)
    (cut2_10_8_us r 1 h11)
    (cut2_8_z_10s r 8 h10)
    (cut4_2_z_8s r 2 h14)
    (cut4_7_z_us r 2 4 h21)
    (cut4_1_z_7s r 2 h17)
    (cut4_10_z_us r 2 1 h20)
    (cut4_8_z_10s r 2 h9)
    (cut7_2_z_8s r 4 h12)
    (cut7_4_z_us r 4 2 h23)
    (cut7_1_z_us r 4 7 h24)
    (cut7_10_z_us r 4 1 h19)
    (cut7_8_z_10p r 4 h29)
    (cut1_2_7_8s r h8)
    (cut1_4_7_us r 2 h18)
    (cut1_7_z_us r 7 4 h22)
    (cut1_10_7_us r 1 h16)
    (cut1_8_7_10s r h6)
    (cut10_2_z_up r 1 8)
    (cut10_4_z_up r 1 2)
    (cut10_7_z_up r 1 4)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut8_2_10_up r 8 h26)
    (cut8_4_10_up r 2 h27)
    (cut8_7_10_up r 4 h28)
    (cut8_1_10_up r 7 h25)
    (cut8_10_z_up r 10 1 h30)

theorem seed30019 (r : Model) : Yes (asgn r) (seeds 30019) :=
  moveClause r 30019 (sparseMask 0x8b03bd03d1041304d905c705db060f06af06c1081b082d084b08b308c508ef0a7d0b030b6b30d930dd30ef30f931633167326b326d3277327932c532c733573563356537973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq7134 r) rfl
  let h9 := neg h (eq7133 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6759 r) rfl
  let h15 := neg h (eq6754 r) rfl
  let h16 := neg h (eq6753 r) rfl
  let h17 := neg h (eq6623 r) rfl
  let h18 := neg h (eq6621 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq1048 r) rfl
  let h28 := neg h (eq1039 r) rfl
  let h29 := neg h (eq866 r) rfl
  let h30 := neg h (eq857 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq741 r) rfl
  let h33 := neg h (eq622 r) rfl
  let h34 := neg h (eq490 r) rfl
  let h35 := neg h (eq480 r) rfl
  sixTest r.q 2 4 8 3 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_8_5_us r 4 h19)
    (cut2_3_5_8s r h9)
    (cut2_7_5_us r 3 h20)
    (cut2_5_z_7s r 5 h18)
    (cut4_2_z_5s r 2 h21)
    (cut4_8_z_us r 2 4 h24)
    (cut4_3_z_8s r 2 h15)
    (cut4_7_z_us r 2 3 h28)
    (cut4_5_z_7s r 2 h12)
    (cut8_2_z_us r 4 5 h34)
    (cut8_4_z_us r 4 2 h31)
    (cut8_3_z_us r 4 8 h33)
    (cut8_7_z_us r 4 3 h26)
    (cut8_5_z_us r 4 7 h29)
    (cut3_2_8_5s r h8)
    (cut3_4_8_us r 2 h16)
    (cut3_8_z_us r 8 4 h25)
    (cut3_7_8_us r 3 h14)
    (cut3_5_8_7s r h7)
    (cut7_2_z_us r 3 5 h35)
    (cut7_4_z_us r 3 2 h32)
    (cut7_8_z_us r 3 4 h23)
    (cut7_3_z_8s r 3 h13)
    (cut7_5_z_us r 3 7 h30)
    (cut5_2_7_us r 5 h17)
    (cut5_4_7_us r 2 h11)
    (cut5_8_7_us r 4 h10)
    (cut5_3_7_8s r h6)
    (cut5_7_z_us r 7 3 h27)

theorem seed30020 (r : Model) : Yes (asgn r) (seeds 30020) :=
  moveClause r 30020 (sparseMask 0x8f03bd03d1041304d905c705db06ed07810791081b083d084b08b308c508ef0a7d0b030b6b311b311f312f3139316b316f326b326d3277327932c932cb33df36613663379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7418 r) rfl
  let h7 := neg h (eq7417 r) rfl
  let h8 := neg h (eq7261 r) rfl
  let h9 := neg h (eq7260 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6759 r) rfl
  let h15 := neg h (eq6754 r) rfl
  let h16 := neg h (eq6753 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6587 r) rfl
  let h22 := neg h (eq6585 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq1063 r) rfl
  let h27 := neg h (eq1056 r) rfl
  let h28 := neg h (eq1039 r) rfl
  let h29 := neg h (eq970 r) rfl
  let h30 := neg h (eq962 r) rfl
  let h31 := neg h (eq751 r) rfl
  let h32 := neg h (eq741 r) rfl
  let h33 := neg h (eq622 r) rfl
  let h34 := neg h (eq490 r) rfl
  let h35 := neg h (eq480 r) rfl
  sixTest r.q 2 4 8 3 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h22)
    (cut2_8_6_us r 4 h19)
    (cut2_3_6_8s r h9)
    (cut2_7_6_us r 3 h20)
    (cut2_6_z_7s r 6 h18)
    (cut4_2_z_6s r 2 h21)
    (cut4_8_z_us r 2 4 h24)
    (cut4_3_z_8s r 2 h15)
    (cut4_7_z_us r 2 3 h28)
    (cut4_6_z_7s r 2 h12)
    (cut8_2_z_us r 4 6 h34)
    (cut8_4_z_us r 4 2 h31)
    (cut8_3_z_us r 4 8 h33)
    (cut8_7_z_us r 4 3 h26)
    (cut8_6_z_us r 4 7 h29)
    (cut3_2_8_6s r h8)
    (cut3_4_8_us r 2 h16)
    (cut3_8_z_us r 8 4 h25)
    (cut3_7_8_us r 3 h14)
    (cut3_6_8_7s r h7)
    (cut7_2_z_us r 3 6 h35)
    (cut7_4_z_us r 3 2 h32)
    (cut7_8_z_us r 3 4 h23)
    (cut7_3_z_8s r 3 h13)
    (cut7_6_z_us r 3 7 h30)
    (cut6_2_7_us r 6 h17)
    (cut6_4_7_us r 2 h11)
    (cut6_8_7_us r 4 h10)
    (cut6_3_7_8s r h6)
    (cut6_7_z_us r 7 3 h27)

theorem seed30021 (r : Model) : Yes (asgn r) (seeds 30021) :=
  moveClause r 30021 (sparseMask 0x8b03d1041304d905db062106be08b308c509b509bf09d00a7d0b150b6b30d930dd30f9310d320d3211326b326d327d32f332f5339735633565386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq786 r) rfl
  let h6 := neg h (eq7522 r) rfl
  let h7 := neg h (eq7521 r) rfl
  let h8 := neg h (eq7134 r) rfl
  let h9 := neg h (eq7133 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6762 r) rfl
  let h14 := neg h (eq6754 r) rfl
  let h15 := neg h (eq6753 r) rfl
  let h16 := neg h (eq6708 r) rfl
  let h17 := neg h (eq6706 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6554 r) rfl
  let h21 := neg h (eq6552 r) rfl
  let h22 := neg h (eq1249 r) rfl
  let h23 := neg h (eq1244 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1115 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 8 3 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h21)
    (cut2_8_5_us r 4 h19)
    (cut2_3_5_8s r h9)
    (cut2_10_5_us r 3 h18)
    (cut2_5_z_10s r 5 h17)
    (cut4_2_z_5s r 2 h20)
    (cut4_8_z_us r 2 4 h24)
    (cut4_3_z_8s r 2 h14)
    (cut4_10_z_us r 2 3 h23)
    (cut4_5_z_10s r 2 h12)
    (cut8_2_z_us r 4 5 h28)
    (cut8_4_z_us r 4 2 h26)
    (cut8_3_z_us r 4 8 h27)
    (cut8_10_z_up r 4 3 h30)
    (cut8_5_z_10p r 4 h29)
    (cut3_2_8_5s r h8)
    (cut3_4_8_us r 2 h15)
    (cut3_8_z_us r 8 4 h25)
    (cut3_10_8_us r 3 h13)
    (cut3_5_8_10s r h7)
    (cut10_2_z_up r 3 5)
    (cut10_4_z_up r 3 2)
    (cut10_8_z_up r 3 4)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut5_2_10_us r 5 h16)
    (cut5_4_10_us r 2 h11)
    (cut5_8_10_us r 4 h10)
    (cut5_3_10_8s r h6)
    (cut5_10_z_us r 10 3 h22)

theorem seed30022 (r : Model) : Yes (asgn r) (seeds 30022) :=
  moveClause r 30022 (sparseMask 0x8b03a703e2041904ea05b105ec0609069b06d0075b076f079e093d094b09610a7d0af90b7130d930dd30e531033123312732833285328b328d32b932bb33493573357536b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7304 r) rfl
  let h7 := neg h (eq7303 r) rfl
  let h8 := neg h (eq7142 r) rfl
  let h9 := neg h (eq7141 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6766 r) rfl
  let h16 := neg h (eq6765 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1202 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq469 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq976 r) rfl
  sixTest r.q 2 4 9 3 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_9_5_us r 4 h19)
    (cut2_3_5_9s r h9)
    (cut2_6_5_us r 3 h20)
    (cut2_5_z_6s r 5 h18)
    (cut4_2_z_5s r 2 h21)
    (cut4_9_z_us r 2 4 h24)
    (cut4_3_z_9s r 2 h15)
    (cut4_6_z_us r 2 3 h27)
    (cut4_5_z_6s r 2 h12)
    (cut9_2_z_up r 4 5 h31)
    (cut9_4_z_up r 4 2 h33)
    (cut9_3_z_up r 4 9 h32)
    (cut9_6_z_up r 4 3 h35)
    (cut9_5_z_up r 4 6 h34)
    (cut3_2_9_5s r h8)
    (cut3_4_9_us r 2 h16)
    (cut3_9_z_us r 9 4 h25)
    (cut3_6_9_us r 3 h14)
    (cut3_5_9_6s r h7)
    (cut6_2_z_us r 3 5 h30)
    (cut6_4_z_us r 3 2 h29)
    (cut6_9_z_us r 3 4 h23)
    (cut6_3_z_9s r 3 h13)
    (cut6_5_z_us r 3 6 h28)
    (cut5_2_6_us r 5 h17)
    (cut5_4_6_us r 2 h11)
    (cut5_9_6_us r 4 h10)
    (cut5_3_6_9s r h6)
    (cut5_6_z_us r 6 3 h26)

theorem seed30023 (r : Model) : Yes (asgn r) (seeds 30023) :=
  moveClause r 30023 (sparseMask 0x8b03bd03e2041904ea05c705ec060f06af06d0081b082d0856093d094b09690a7d0b030b7130d930dd30ef31033163316732833285328f329132c532c7335b3573357537a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7142 r) rfl
  let h9 := neg h (eq7141 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6771 r) rfl
  let h15 := neg h (eq6766 r) rfl
  let h16 := neg h (eq6765 r) rfl
  let h17 := neg h (eq6623 r) rfl
  let h18 := neg h (eq6621 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq1039 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 4 9 3 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_9_5_us r 4 h19)
    (cut2_3_5_9s r h9)
    (cut2_7_5_us r 3 h20)
    (cut2_5_z_7s r 5 h18)
    (cut4_2_z_5s r 2 h21)
    (cut4_9_z_us r 2 4 h24)
    (cut4_3_z_9s r 2 h15)
    (cut4_7_z_us r 2 3 h27)
    (cut4_5_z_7s r 2 h12)
    (cut9_2_z_up r 4 5 h31)
    (cut9_4_z_up r 4 2 h33)
    (cut9_3_z_up r 4 9 h32)
    (cut9_7_z_up r 4 3 h35)
    (cut9_5_z_up r 4 7 h34)
    (cut3_2_9_5s r h8)
    (cut3_4_9_us r 2 h16)
    (cut3_9_z_us r 9 4 h25)
    (cut3_7_9_us r 3 h14)
    (cut3_5_9_7s r h7)
    (cut7_2_z_us r 3 5 h30)
    (cut7_4_z_us r 3 2 h29)
    (cut7_9_z_us r 3 4 h23)
    (cut7_3_z_9s r 3 h13)
    (cut7_5_z_us r 3 7 h28)
    (cut5_2_7_us r 5 h17)
    (cut5_4_7_us r 2 h11)
    (cut5_9_7_us r 4 h10)
    (cut5_3_7_9s r h6)
    (cut5_7_z_us r 7 3 h26)

theorem seed30024 (r : Model) : Yes (asgn r) (seeds 30024) :=
  moveClause r 30024 (sparseMask 0x8f03bd03e2041904ea05c705ec06ed0781079e081b083d0856093d094b09690a7d0b030b71311b311f312f3143316b316f32833285328f329132c932cb33e33673367537ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7426 r) rfl
  let h7 := neg h (eq7425 r) rfl
  let h8 := neg h (eq7270 r) rfl
  let h9 := neg h (eq7269 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6771 r) rfl
  let h15 := neg h (eq6766 r) rfl
  let h16 := neg h (eq6765 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6605 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6587 r) rfl
  let h22 := neg h (eq6585 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1184 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1039 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 2 4 9 3 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h22)
    (cut2_9_6_us r 4 h19)
    (cut2_3_6_9s r h9)
    (cut2_7_6_us r 3 h20)
    (cut2_6_z_7s r 6 h18)
    (cut4_2_z_6s r 2 h21)
    (cut4_9_z_us r 2 4 h24)
    (cut4_3_z_9s r 2 h15)
    (cut4_7_z_us r 2 3 h27)
    (cut4_6_z_7s r 2 h12)
    (cut9_2_z_up r 4 6 h31)
    (cut9_4_z_up r 4 2 h33)
    (cut9_3_z_up r 4 9 h32)
    (cut9_7_z_up r 4 3 h35)
    (cut9_6_z_up r 4 7 h34)
    (cut3_2_9_6s r h8)
    (cut3_4_9_us r 2 h16)
    (cut3_9_z_us r 9 4 h25)
    (cut3_7_9_us r 3 h14)
    (cut3_6_9_7s r h7)
    (cut7_2_z_us r 3 6 h30)
    (cut7_4_z_us r 3 2 h29)
    (cut7_9_z_us r 3 4 h23)
    (cut7_3_z_9s r 3 h13)
    (cut7_6_z_us r 3 7 h28)
    (cut6_2_7_us r 6 h17)
    (cut6_4_7_us r 2 h11)
    (cut6_9_7_us r 4 h10)
    (cut6_3_7_9s r h6)
    (cut6_7_z_us r 7 3 h26)

theorem seed30025 (r : Model) : Yes (asgn r) (seeds 30025) :=
  moveClause r 30025 (sparseMask 0x8b03d103e2041904d804ea05db05ec061506c106d008c508d508f6093d094b096e0a7d0b0b0b7130d930dd30f9310331a131a532833285329332d332d5336f35733575385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7514 r) rfl
  let h7 := neg h (eq7513 r) rfl
  let h8 := neg h (eq7142 r) rfl
  let h9 := neg h (eq7141 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6773 r) rfl
  let h14 := neg h (eq6766 r) rfl
  let h15 := neg h (eq6765 r) rfl
  let h16 := neg h (eq6654 r) rfl
  let h17 := neg h (eq6652 r) rfl
  let h18 := neg h (eq6573 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6554 r) rfl
  let h21 := neg h (eq6552 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1124 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq621 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 9 3 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h21)
    (cut2_9_5_us r 4 h18)
    (cut2_3_5_9s r h9)
    (cut2_8_5_us r 3 h19)
    (cut2_5_z_8s r 5 h17)
    (cut4_2_z_5s r 2 h20)
    (cut4_9_z_us r 2 4 h22)
    (cut4_3_z_9s r 2 h14)
    (cut4_8_z_us r 2 3 h25)
    (cut4_5_z_8s r 2 h12)
    (cut9_2_z_up r 4 5 h29)
    (cut9_4_z_up r 4 2 h32)
    (cut9_3_z_up r 4 9 h31)
    (cut9_8_z_up r 4 3 h34)
    (cut9_5_z_up r 4 8 h33)
    (cut3_2_9_5s r h8)
    (cut3_4_9_us r 2 h15)
    (cut3_9_z_us r 9 4 h23)
    (cut3_8_9_us r 3 h13)
    (cut3_5_9_8s r h7)
    (cut8_2_z_us r 3 5 h28)
    (cut8_4_z_us r 3 2 h27)
    (cut8_9_z_up r 3 4 h35)
    (cut8_3_z_9p r 3 h30)
    (cut8_5_z_us r 3 8 h26)
    (cut5_2_8_us r 5 h16)
    (cut5_4_8_us r 2 h11)
    (cut5_9_8_us r 4 h10)
    (cut5_3_8_9s r h6)
    (cut5_8_z_us r 8 3 h24)

theorem seed30026 (r : Model) : Yes (asgn r) (seeds 30026) :=
  moveClause r 30026 (sparseMask 0x8f03d103e2041904d804ea05db05ec06f30791079e08c508e308f6093d094b096e0a7d0b0b0b71311b311f3139314331a931ad32833285329332d732d933f136733675385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7516 r) rfl
  let h7 := neg h (eq7515 r) rfl
  let h8 := neg h (eq7270 r) rfl
  let h9 := neg h (eq7269 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6773 r) rfl
  let h14 := neg h (eq6766 r) rfl
  let h15 := neg h (eq6765 r) rfl
  let h16 := neg h (eq6658 r) rfl
  let h17 := neg h (eq6656 r) rfl
  let h18 := neg h (eq6605 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6587 r) rfl
  let h21 := neg h (eq6585 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1124 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq621 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 9 3 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h21)
    (cut2_9_6_us r 4 h18)
    (cut2_3_6_9s r h9)
    (cut2_8_6_us r 3 h19)
    (cut2_6_z_8s r 6 h17)
    (cut4_2_z_6s r 2 h20)
    (cut4_9_z_us r 2 4 h22)
    (cut4_3_z_9s r 2 h14)
    (cut4_8_z_us r 2 3 h25)
    (cut4_6_z_8s r 2 h12)
    (cut9_2_z_up r 4 6 h29)
    (cut9_4_z_up r 4 2 h32)
    (cut9_3_z_up r 4 9 h31)
    (cut9_8_z_up r 4 3 h34)
    (cut9_6_z_up r 4 8 h33)
    (cut3_2_9_6s r h8)
    (cut3_4_9_us r 2 h15)
    (cut3_9_z_us r 9 4 h23)
    (cut3_8_9_us r 3 h13)
    (cut3_6_9_8s r h7)
    (cut8_2_z_us r 3 6 h28)
    (cut8_4_z_us r 3 2 h27)
    (cut8_9_z_up r 3 4 h35)
    (cut8_3_z_9p r 3 h30)
    (cut8_6_z_us r 3 8 h26)
    (cut6_2_8_us r 6 h16)
    (cut6_4_8_us r 2 h11)
    (cut6_9_8_us r 4 h10)
    (cut6_3_8_9s r h6)
    (cut6_8_z_us r 8 3 h24)

theorem seed30027 (r : Model) : Yes (asgn r) (seeds 30027) :=
  moveClause r 30027 (sparseMask 0x9303d103e2041904c404d804ea05db05ec07bb084b085608c508ef08f6093d094b0968096e0a7d0b0b0b71315b315f3177318131b131b532833285329332db32dd376b376d3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7517 r) rfl
  let h7 := neg h (eq7394 r) rfl
  let h8 := neg h (eq7393 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq6636 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1184 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq611 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 9 3 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h19)
    (cut2_9_7_us r 4 h16)
    (cut2_3_7_9s r h8)
    (cut2_8_7_us r 3 h17)
    (cut2_7_z_8s r 7 h15)
    (cut4_2_z_7s r 2 h18)
    (cut4_9_z_us r 2 4 h20)
    (cut4_3_z_9s r 2 h12)
    (cut4_8_z_us r 2 3 h23)
    (cut4_7_z_8s r 2 h10)
    (cut9_2_z_up r 4 7 h27)
    (cut9_4_z_up r 4 2 h31)
    (cut9_3_z_up r 4 9 h30)
    (cut9_8_z_up r 4 3 h33)
    (cut9_7_z_up r 4 8 h32)
    (cut3_2_9_7s r h7)
    (cut3_4_9_us r 2 h13)
    (cut3_9_z_us r 9 4 h21)
    (cut3_8_9_us r 3 h11)
    (cut3_7_9_8s r h6)
    (cut8_2_z_us r 3 7 h26)
    (cut8_4_z_us r 3 2 h25)
    (cut8_9_z_up r 3 4 h35)
    (cut8_3_z_9p r 3 h29)
    (cut8_7_z_us r 3 8 h24)
    (cut7_2_8_us r 7 h14)
    (cut7_4_8_us r 2 h9)
    (cut7_9_8_up r 4 h34)
    (cut7_3_8_9p r h28)
    (cut7_8_z_us r 8 3 h22)

theorem seed30028 (r : Model) : Yes (asgn r) (seeds 30028) :=
  moveClause r 30028 (sparseMask 0x9303e2041904c004ea05ec07c7093d094b096609b509cd0a7d0b150b71315b315f3181318b321d322132833285329532fb32fd376b376d38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7575 r) rfl
  let h7 := neg h (eq7394 r) rfl
  let h8 := neg h (eq7393 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6774 r) rfl
  let h12 := neg h (eq6766 r) rfl
  let h13 := neg h (eq6765 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6714 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1256 r) rfl
  let h21 := neg h (eq1244 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1184 r) rfl
  let h24 := pos h (eq498 r) rfl
  let h25 := pos h (eq609 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq1204 r) rfl
  sixTest r.q 2 4 9 3 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h19)
    (cut2_9_7_us r 4 h17)
    (cut2_3_7_9s r h8)
    (cut2_10_7_us r 3 h16)
    (cut2_7_z_10s r 7 h15)
    (cut4_2_z_7s r 2 h18)
    (cut4_9_z_us r 2 4 h22)
    (cut4_3_z_9s r 2 h12)
    (cut4_10_z_us r 2 3 h21)
    (cut4_7_z_10s r 2 h10)
    (cut9_2_z_up r 4 7 h24)
    (cut9_4_z_up r 4 2 h27)
    (cut9_3_z_up r 4 9 h26)
    (cut9_10_z_up r 4 3)
    (cut9_7_z_10p r 4)
    (cut3_2_9_7s r h7)
    (cut3_4_9_us r 2 h13)
    (cut3_9_z_us r 9 4 h23)
    (cut3_10_9_us r 3 h11)
    (cut3_7_9_10s r h6)
    (cut10_2_z_up r 3 7)
    (cut10_4_z_up r 3 2)
    (cut10_9_z_up r 3 4)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h14)
    (cut7_4_10_us r 2 h9)
    (cut7_9_10_up r 4 h28)
    (cut7_3_10_9p r h25)
    (cut7_10_z_us r 10 3 h20)

theorem seed30029 (r : Model) : Yes (asgn r) (seeds 30029) :=
  moveClause r 30029 (sparseMask 0x9301fd02aa03e205ec07c10856094b0969099109b509ca0a490a7d0b75315b315f3181318b31e931ed32033207322732eb32ed373f374138b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7557 r) rfl
  let h7 := neg h (eq7372 r) rfl
  let h8 := neg h (eq7371 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6636 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1226 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1191 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 2 4 10 1 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h19)
    (cut2_10_7_us r 4 h16)
    (cut2_1_7_10s r h7)
    (cut2_9_7_us r 1 h17)
    (cut2_7_z_9s r 7 h15)
    (cut4_2_z_7s r 2 h18)
    (cut4_10_z_us r 2 4 h20)
    (cut4_1_z_10s r 2 h12)
    (cut4_9_z_us r 2 1 h23)
    (cut4_7_z_9s r 2 h10)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_7_z_up r 4 9)
    (cut1_2_10_7s r h8)
    (cut1_4_10_us r 2 h13)
    (cut1_10_z_us r 10 4 h21)
    (cut1_9_10_us r 1 h11)
    (cut1_7_10_9s r h6)
    (cut9_2_z_up r 1 7 h25)
    (cut9_4_z_up r 1 2 h26)
    (cut9_10_z_up r 1 4)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h27)
    (cut7_2_9_us r 7 h14)
    (cut7_4_9_us r 2 h9)
    (cut7_10_9_up r 4 h28)
    (cut7_1_9_10p r h24)
    (cut7_9_z_us r 9 1 h22)

theorem seed30030 (r : Model) : Yes (asgn r) (seeds 30030) :=
  moveClause r 30030 (sparseMask 0x8b03a7041f05b10609069b075b076f09a909b509c70a7d0af90b7530d930dd30e5310d31233127329b329d32a332a532b932bb334d3583358536c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq774 r) rfl
  let h6 := neg h (eq7311 r) rfl
  let h7 := neg h (eq7310 r) rfl
  let h8 := neg h (eq7150 r) rfl
  let h9 := neg h (eq7149 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6778 r) rfl
  let h16 := neg h (eq6777 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq6578 r) rfl
  let h20 := neg h (eq6558 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1253 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq953 r) rfl
  let h27 := neg h (eq943 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq730 r) rfl
  let h30 := neg h (eq469 r) rfl
  sixTest r.q 2 4 10 3 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_10_5_us r 4 h19)
    (cut2_3_5_10s r h9)
    (cut2_6_5_us r 3 h20)
    (cut2_5_z_6s r 5 h18)
    (cut4_2_z_5s r 2 h21)
    (cut4_10_z_us r 2 4 h24)
    (cut4_3_z_10s r 2 h15)
    (cut4_6_z_us r 2 3 h27)
    (cut4_5_z_6s r 2 h12)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut10_5_z_up r 4 6)
    (cut3_2_10_5s r h8)
    (cut3_4_10_us r 2 h16)
    (cut3_10_z_us r 10 4 h25)
    (cut3_6_10_us r 3 h14)
    (cut3_5_10_6s r h7)
    (cut6_2_z_us r 3 5 h30)
    (cut6_4_z_us r 3 2 h29)
    (cut6_10_z_us r 3 4 h23)
    (cut6_3_z_10s r 3 h13)
    (cut6_5_z_us r 3 6 h28)
    (cut5_2_6_us r 5 h17)
    (cut5_4_6_us r 2 h11)
    (cut5_10_6_us r 4 h10)
    (cut5_3_6_10s r h6)
    (cut5_6_z_us r 6 3 h26)

theorem seed30031 (r : Model) : Yes (asgn r) (seeds 30031) :=
  moveClause r 30031 (sparseMask 0x8b03bd041f05c7060f06af081b082d09a909b509cd0a7d0b030b7530d930dd30ef310d31633167329b329d32a732a932c532c7335f3583358537b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq7150 r) rfl
  let h9 := neg h (eq7149 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6784 r) rfl
  let h14 := neg h (eq6783 r) rfl
  let h15 := neg h (eq6778 r) rfl
  let h16 := neg h (eq6777 r) rfl
  let h17 := neg h (eq6623 r) rfl
  let h18 := neg h (eq6621 r) rfl
  let h19 := neg h (eq6578 r) rfl
  let h20 := neg h (eq6563 r) rfl
  let h21 := neg h (eq6554 r) rfl
  let h22 := neg h (eq6552 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq1048 r) rfl
  let h27 := neg h (eq1039 r) rfl
  let h28 := neg h (eq857 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 2 4 10 3 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h22)
    (cut2_10_5_us r 4 h19)
    (cut2_3_5_10s r h9)
    (cut2_7_5_us r 3 h20)
    (cut2_5_z_7s r 5 h18)
    (cut4_2_z_5s r 2 h21)
    (cut4_10_z_us r 2 4 h24)
    (cut4_3_z_10s r 2 h15)
    (cut4_7_z_us r 2 3 h27)
    (cut4_5_z_7s r 2 h12)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_5_z_up r 4 7)
    (cut3_2_10_5s r h8)
    (cut3_4_10_us r 2 h16)
    (cut3_10_z_us r 10 4 h25)
    (cut3_7_10_us r 3 h14)
    (cut3_5_10_7s r h7)
    (cut7_2_z_us r 3 5 h30)
    (cut7_4_z_us r 3 2 h29)
    (cut7_10_z_us r 3 4 h23)
    (cut7_3_z_10s r 3 h13)
    (cut7_5_z_us r 3 7 h28)
    (cut5_2_7_us r 5 h17)
    (cut5_4_7_us r 2 h11)
    (cut5_10_7_us r 4 h10)
    (cut5_3_7_10s r h6)
    (cut5_7_z_us r 7 3 h26)

theorem seed30032 (r : Model) : Yes (asgn r) (seeds 30032) :=
  moveClause r 30032 (sparseMask 0x8f03bd041f05c706ed0781081b083d09a909b509cd0a7d0b030b75311b311f312f314d316b316f329b329d32a732a932c932cb33e73685368737bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7434 r) rfl
  let h7 := neg h (eq7433 r) rfl
  let h8 := neg h (eq7279 r) rfl
  let h9 := neg h (eq7278 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6784 r) rfl
  let h14 := neg h (eq6783 r) rfl
  let h15 := neg h (eq6778 r) rfl
  let h16 := neg h (eq6777 r) rfl
  let h17 := neg h (eq6627 r) rfl
  let h18 := neg h (eq6625 r) rfl
  let h19 := neg h (eq6610 r) rfl
  let h20 := neg h (eq6595 r) rfl
  let h21 := neg h (eq6587 r) rfl
  let h22 := neg h (eq6585 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1244 r) rfl
  let h25 := neg h (eq1238 r) rfl
  let h26 := neg h (eq1056 r) rfl
  let h27 := neg h (eq1039 r) rfl
  let h28 := neg h (eq962 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq480 r) rfl
  sixTest r.q 2 4 10 3 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h22)
    (cut2_10_6_us r 4 h19)
    (cut2_3_6_10s r h9)
    (cut2_7_6_us r 3 h20)
    (cut2_6_z_7s r 6 h18)
    (cut4_2_z_6s r 2 h21)
    (cut4_10_z_us r 2 4 h24)
    (cut4_3_z_10s r 2 h15)
    (cut4_7_z_us r 2 3 h27)
    (cut4_6_z_7s r 2 h12)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_6_z_up r 4 7)
    (cut3_2_10_6s r h8)
    (cut3_4_10_us r 2 h16)
    (cut3_10_z_us r 10 4 h25)
    (cut3_7_10_us r 3 h14)
    (cut3_6_10_7s r h7)
    (cut7_2_z_us r 3 6 h30)
    (cut7_4_z_us r 3 2 h29)
    (cut7_10_z_us r 3 4 h23)
    (cut7_3_z_10s r 3 h13)
    (cut7_6_z_us r 3 7 h28)
    (cut6_2_7_us r 6 h17)
    (cut6_4_7_us r 2 h11)
    (cut6_10_7_us r 4 h10)
    (cut6_3_7_10s r h6)
    (cut6_7_z_us r 7 3 h26)

theorem seed30033 (r : Model) : Yes (asgn r) (seeds 30033) :=
  moveClause r 30033 (sparseMask 0x8b03d1041f04d605db061506c108c508d509a909b509d00a7d0b0b0b7530d930dd30f9310d31a131a5329b329d32ab32d332d5337335833585386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq780 r) rfl
  let h6 := neg h (eq7522 r) rfl
  let h7 := neg h (eq7521 r) rfl
  let h8 := neg h (eq7150 r) rfl
  let h9 := neg h (eq7149 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6785 r) rfl
  let h14 := neg h (eq6778 r) rfl
  let h15 := neg h (eq6777 r) rfl
  let h16 := neg h (eq6654 r) rfl
  let h17 := neg h (eq6652 r) rfl
  let h18 := neg h (eq6578 r) rfl
  let h19 := neg h (eq6568 r) rfl
  let h20 := neg h (eq6554 r) rfl
  let h21 := neg h (eq6552 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1132 r) rfl
  let h25 := neg h (eq1124 r) rfl
  let h26 := neg h (eq866 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq620 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 10 3 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_5_us r 2 h21)
    (cut2_10_5_us r 4 h18)
    (cut2_3_5_10s r h9)
    (cut2_8_5_us r 3 h19)
    (cut2_5_z_8s r 5 h17)
    (cut4_2_z_5s r 2 h20)
    (cut4_10_z_us r 2 4 h22)
    (cut4_3_z_10s r 2 h14)
    (cut4_8_z_us r 2 3 h25)
    (cut4_5_z_8s r 2 h12)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_5_z_up r 4 8)
    (cut3_2_10_5s r h8)
    (cut3_4_10_us r 2 h15)
    (cut3_10_z_us r 10 4 h23)
    (cut3_8_10_us r 3 h13)
    (cut3_5_10_8s r h7)
    (cut8_2_z_us r 3 5 h28)
    (cut8_4_z_us r 3 2 h27)
    (cut8_10_z_up r 3 4 h30)
    (cut8_3_z_10p r 3 h29)
    (cut8_5_z_us r 3 8 h26)
    (cut5_2_8_us r 5 h16)
    (cut5_4_8_us r 2 h11)
    (cut5_10_8_us r 4 h10)
    (cut5_3_8_10s r h6)
    (cut5_8_z_us r 8 3 h24)

theorem seed30034 (r : Model) : Yes (asgn r) (seeds 30034) :=
  moveClause r 30034 (sparseMask 0x8f03d1041f04d605db06f3079108c508e309a909b509d00a7d0b0b0b75311b311f3139314d31a931ad329b329d32ab32d732d933f536853687386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7524 r) rfl
  let h7 := neg h (eq7523 r) rfl
  let h8 := neg h (eq7279 r) rfl
  let h9 := neg h (eq7278 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6785 r) rfl
  let h14 := neg h (eq6778 r) rfl
  let h15 := neg h (eq6777 r) rfl
  let h16 := neg h (eq6658 r) rfl
  let h17 := neg h (eq6656 r) rfl
  let h18 := neg h (eq6610 r) rfl
  let h19 := neg h (eq6600 r) rfl
  let h20 := neg h (eq6587 r) rfl
  let h21 := neg h (eq6585 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1124 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq751 r) rfl
  let h28 := neg h (eq490 r) rfl
  let h29 := pos h (eq620 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 10 3 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h21)
    (cut2_10_6_us r 4 h18)
    (cut2_3_6_10s r h9)
    (cut2_8_6_us r 3 h19)
    (cut2_6_z_8s r 6 h17)
    (cut4_2_z_6s r 2 h20)
    (cut4_10_z_us r 2 4 h22)
    (cut4_3_z_10s r 2 h14)
    (cut4_8_z_us r 2 3 h25)
    (cut4_6_z_8s r 2 h12)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_6_z_up r 4 8)
    (cut3_2_10_6s r h8)
    (cut3_4_10_us r 2 h15)
    (cut3_10_z_us r 10 4 h23)
    (cut3_8_10_us r 3 h13)
    (cut3_6_10_8s r h7)
    (cut8_2_z_us r 3 6 h28)
    (cut8_4_z_us r 3 2 h27)
    (cut8_10_z_up r 3 4 h30)
    (cut8_3_z_10p r 3 h29)
    (cut8_6_z_us r 3 8 h26)
    (cut6_2_8_us r 6 h16)
    (cut6_4_8_us r 2 h11)
    (cut6_10_8_us r 4 h10)
    (cut6_3_8_10s r h6)
    (cut6_8_z_us r 8 3 h24)

theorem seed30035 (r : Model) : Yes (asgn r) (seeds 30035) :=
  moveClause r 30035 (sparseMask 0x9303d1041f04c204d605db07bb084b08c508ef09a909b509cc09d00a7d0b0b0b75315b315f3177318b31b131b5329b329d32ab32db32dd377f37813873) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7525 r) rfl
  let h7 := neg h (eq7404 r) rfl
  let h8 := neg h (eq7403 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6778 r) rfl
  let h13 := neg h (eq6777 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq6641 r) rfl
  let h17 := neg h (eq6631 r) rfl
  let h18 := neg h (eq6619 r) rfl
  let h19 := neg h (eq6617 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1238 r) rfl
  let h22 := neg h (eq1145 r) rfl
  let h23 := neg h (eq1124 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq751 r) rfl
  let h26 := neg h (eq490 r) rfl
  let h27 := pos h (eq610 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 2 4 10 3 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_7_us r 2 h19)
    (cut2_10_7_us r 4 h16)
    (cut2_3_7_10s r h8)
    (cut2_8_7_us r 3 h17)
    (cut2_7_z_8s r 7 h15)
    (cut4_2_z_7s r 2 h18)
    (cut4_10_z_us r 2 4 h20)
    (cut4_3_z_10s r 2 h12)
    (cut4_8_z_us r 2 3 h23)
    (cut4_7_z_8s r 2 h10)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_7_z_up r 4 8)
    (cut3_2_10_7s r h7)
    (cut3_4_10_us r 2 h13)
    (cut3_10_z_us r 10 4 h21)
    (cut3_8_10_us r 3 h11)
    (cut3_7_10_8s r h6)
    (cut8_2_z_us r 3 7 h26)
    (cut8_4_z_us r 3 2 h25)
    (cut8_10_z_up r 3 4 h30)
    (cut8_3_z_10p r 3 h28)
    (cut8_7_z_us r 3 8 h24)
    (cut7_2_8_us r 7 h14)
    (cut7_4_8_us r 2 h9)
    (cut7_10_8_up r 4 h29)
    (cut7_3_8_10p r h27)
    (cut7_8_z_us r 8 3 h22)

theorem seed30036 (r : Model) : Yes (asgn r) (seeds 30036) :=
  moveClause r 30036 (sparseMask 0x8f03e2041f05ec06f9079e094b096109a909b50a7d0b110b75311b311f3143314d31e131e5329b329d32ad32e732e934033685368738d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7574 r) rfl
  let h7 := neg h (eq7573 r) rfl
  let h8 := neg h (eq7279 r) rfl
  let h9 := neg h (eq7278 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6786 r) rfl
  let h14 := neg h (eq6778 r) rfl
  let h15 := neg h (eq6777 r) rfl
  let h16 := neg h (eq6686 r) rfl
  let h17 := neg h (eq6684 r) rfl
  let h18 := neg h (eq6610 r) rfl
  let h19 := neg h (eq6605 r) rfl
  let h20 := neg h (eq6587 r) rfl
  let h21 := neg h (eq6585 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1238 r) rfl
  let h24 := neg h (eq1202 r) rfl
  let h25 := neg h (eq1191 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 2 4 10 3 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_6_us r 2 h21)
    (cut2_10_6_us r 4 h18)
    (cut2_3_6_10s r h9)
    (cut2_9_6_us r 3 h19)
    (cut2_6_z_9s r 6 h17)
    (cut4_2_z_6s r 2 h20)
    (cut4_10_z_us r 2 4 h22)
    (cut4_3_z_10s r 2 h14)
    (cut4_9_z_us r 2 3 h25)
    (cut4_6_z_9s r 2 h12)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_6_z_up r 4 9)
    (cut3_2_10_6s r h8)
    (cut3_4_10_us r 2 h15)
    (cut3_10_z_us r 10 4 h23)
    (cut3_9_10_us r 3 h13)
    (cut3_6_10_9s r h7)
    (cut9_2_z_up r 3 6 h26)
    (cut9_4_z_up r 3 2 h27)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h28)
    (cut6_2_9_us r 6 h16)
    (cut6_4_9_us r 2 h11)
    (cut6_10_9_us r 4 h10)
    (cut6_3_9_10s r h6)
    (cut6_9_z_us r 9 3 h24)

theorem seed30037 (r : Model) : Yes (asgn r) (seeds 30037) :=
  moveClause r 30037 (sparseMask 0x9703d003e2041f05da05ec087308f6094b096e09a909b50a7d0b110b753199319d31bd31c531f1329b329d32ad32ef3843384538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7576 r) rfl
  let h7 := neg h (eq7502 r) rfl
  let h8 := neg h (eq7501 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6692 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq6666 r) rfl
  let h16 := neg h (eq6650 r) rfl
  let h17 := neg h (eq6648 r) rfl
  let h18 := neg h (eq1244 r) rfl
  let h19 := neg h (eq1238 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq489 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq1208 r) rfl
  sixTest r.q 2 4 10 3 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut2_4_8_us r 2 h17)
    (cut2_10_8_us r 4 h14)
    (cut2_3_8_10s r h8)
    (cut2_9_8_us r 3 h15)
    (cut2_8_z_9s r 8 h13)
    (cut4_2_z_8s r 2 h16)
    (cut4_10_z_us r 2 4 h18)
    (cut4_3_z_10s r 2 h11)
    (cut4_9_z_us r 2 3 h20)
    (cut4_8_z_9s r 2 h9)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_8_z_up r 4 9)
    (cut3_2_10_8s r h7)
    (cut3_4_10_us r 2 h12)
    (cut3_10_z_us r 10 4 h19)
    (cut3_9_10_us r 3 h10)
    (cut3_8_10_9s r h6)
    (cut9_2_z_up r 3 8 h22)
    (cut9_4_z_up r 3 2 h24)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h25)
    (cut8_2_9_up r 8 h21)
    (cut8_4_9_up r 2 h23)
    (cut8_10_9_up r 4)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h26)

theorem seed30038 (r : Model) : Yes (asgn r) (seeds 30038) :=
  moveClause r 30038 (sparseMask 0x6900c90145018f0201028102af04c50625063d06af06ed078107b1082d083d09e109e90a1d307f308530eb30ed31113115312931313169316d32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7159 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq6562 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq322 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 5 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_1_6_us r 0 h17)
    (cut3_5_6_us r 1 h12)
    (cut3_7_6_5s r h6)
    (cut3_6_z_7s r 6 h10)
    (cut0_3_z_6s r 3 h22)
    (cut0_1_z_us r 3 0 h32)
    (cut0_5_z_us r 3 1 h28)
    (cut0_7_z_5s r 3 h20)
    (cut0_6_z_7s r 3 h16)
    (cut1_3_z_6s r 0 h18)
    (cut1_0_z_us r 0 3 h35)
    (cut1_5_z_us r 0 1 h27)
    (cut1_7_z_5s r 0 h19)
    (cut1_6_z_7s r 0 h14)
    (cut5_3_z_6s r 1 h11)
    (cut5_0_z_us r 1 3 h34)
    (cut5_1_z_us r 1 0 h31)
    (cut5_7_z_us r 1 5 h24)
    (cut5_6_z_7s r 1 h8)
    (cut7_3_z_us r 5 6 h29)
    (cut7_0_z_us r 5 3 h33)
    (cut7_1_z_us r 5 0 h30)
    (cut7_5_z_us r 5 1 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_3_7_us r 6 h9)
    (cut6_0_7_us r 3 h15)
    (cut6_1_7_us r 0 h13)
    (cut6_5_7_us r 1 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed30039 (r : Model) : Yes (asgn r) (seeds 30039) :=
  moveClause r 30039 (sparseMask 0x6900cd016d018f0201029902af04c50609069b06af07030719076f078107b1083d09e109e90a2b308b309130df30e730eb30ed31213125315131553235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6516 r) rfl
  let h21 := neg h (eq6513 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq910 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 6 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_7_us r 3 h20)
    (cut3_1_7_us r 0 h12)
    (cut3_6_7_us r 1 h10)
    (cut3_5_7_6s r h7)
    (cut3_7_z_5s r 7 h11)
    (cut0_3_z_7s r 3 h21)
    (cut0_1_z_us r 3 0 h32)
    (cut0_6_z_us r 3 1 h26)
    (cut0_5_z_6s r 3 h19)
    (cut0_7_z_5s r 3 h17)
    (cut1_3_z_7s r 0 h13)
    (cut1_0_z_us r 0 3 h35)
    (cut1_6_z_us r 0 1 h25)
    (cut1_5_z_6s r 0 h15)
    (cut1_7_z_5s r 0 h16)
    (cut6_3_z_7s r 1 h9)
    (cut6_0_z_us r 1 3 h34)
    (cut6_1_z_us r 1 0 h31)
    (cut6_5_z_us r 1 6 h28)
    (cut6_7_z_us r 1 5 h22)
    (cut5_3_6_7s r h6)
    (cut5_0_6_us r 3 h18)
    (cut5_1_6_us r 0 h14)
    (cut5_6_z_us r 6 1 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_3_z_us r 5 7 h29)
    (cut7_0_z_us r 5 3 h33)
    (cut7_1_z_us r 5 0 h30)
    (cut7_6_z_us r 5 1 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed30040 (r : Model) : Yes (asgn r) (seeds 30040) :=
  moveClause r 30040 (sparseMask 0x6900cd016d01ab0201029902c304d907030719079107bb084b086908e308ef09e109e90a2b308b309131353137315131553171317931af31b3325d325f3277327933eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7291 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6628 r) rfl
  let h17 := neg h (eq6614 r) rfl
  let h18 := neg h (eq6612 r) rfl
  let h19 := neg h (eq6599 r) rfl
  let h20 := neg h (eq6598 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1063 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq910 r) rfl
  let h28 := neg h (eq899 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 6 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h21)
    (cut3_1_7_us r 0 h17)
    (cut3_6_7_us r 1 h12)
    (cut3_8_7_6s r h6)
    (cut3_7_z_8s r 7 h10)
    (cut0_3_z_7s r 3 h22)
    (cut0_1_z_us r 3 0 h32)
    (cut0_6_z_us r 3 1 h28)
    (cut0_8_z_6s r 3 h20)
    (cut0_7_z_8s r 3 h16)
    (cut1_3_z_7s r 0 h18)
    (cut1_0_z_us r 0 3 h35)
    (cut1_6_z_us r 0 1 h27)
    (cut1_8_z_6s r 0 h19)
    (cut1_7_z_8s r 0 h14)
    (cut6_3_z_7s r 1 h11)
    (cut6_0_z_us r 1 3 h34)
    (cut6_1_z_us r 1 0 h31)
    (cut6_8_z_us r 1 6 h24)
    (cut6_7_z_8s r 1 h8)
    (cut8_3_z_us r 6 7 h29)
    (cut8_0_z_us r 6 3 h33)
    (cut8_1_z_us r 6 0 h30)
    (cut8_6_z_us r 6 1 h26)
    (cut8_7_z_us r 6 8 h25)
    (cut7_3_8_us r 7 h9)
    (cut7_0_8_us r 3 h15)
    (cut7_1_8_us r 0 h13)
    (cut7_6_8_us r 1 h7)
    (cut7_8_z_us r 8 6 h23)

theorem seed30041 (r : Model) : Yes (asgn r) (seeds 30041) :=
  moveClause r 30041 (sparseMask 0x6900c9016d018f0201029902af04af04c5060f06af06e7078107cb07df082d083d09e109e90a37307f308530e130e330e930f131113115316131653233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6564 r) rfl
  let h17 := neg h (eq6560 r) rfl
  let h18 := neg h (eq6557 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1009 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 7 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_1_6_us r 0 h14)
    (cut3_7_6_us r 1 h10)
    (cut3_5_6_7s r h7)
    (cut3_6_z_5s r 6 h11)
    (cut0_3_z_6s r 3 h21)
    (cut0_1_z_us r 3 0 h32)
    (cut0_7_z_us r 3 1 h25)
    (cut0_5_z_7s r 3 h17)
    (cut0_6_z_5s r 3 h19)
    (cut1_3_z_6s r 0 h15)
    (cut1_0_z_us r 0 3 h35)
    (cut1_7_z_us r 0 1 h24)
    (cut1_5_z_7s r 0 h13)
    (cut1_6_z_5s r 0 h18)
    (cut7_3_z_us r 1 6 h28)
    (cut7_0_z_us r 1 3 h33)
    (cut7_1_z_us r 1 0 h30)
    (cut7_5_z_us r 1 7 h27)
    (cut7_6_z_us r 1 5 h26)
    (cut5_3_7_6s r h6)
    (cut5_0_7_us r 3 h16)
    (cut5_1_7_us r 0 h12)
    (cut5_7_z_us r 7 1 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_3_z_us r 5 6 h29)
    (cut6_0_z_us r 5 3 h34)
    (cut6_1_z_us r 5 0 h31)
    (cut6_7_z_us r 5 1 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed30042 (r : Model) : Yes (asgn r) (seeds 30042) :=
  moveClause r 30042 (sparseMask 0x6900c9018f01ab020102af02c304c504d906f3079107cb07df084b086d08ef09e109e90a37307f3085311131153133313b3173317531a731ab32493273327533df33eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7291 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6630 r) rfl
  let h16 := neg h (eq6629 r) rfl
  let h17 := neg h (eq6601 r) rfl
  let h18 := neg h (eq6597 r) rfl
  let h19 := neg h (eq6582 r) rfl
  let h20 := neg h (eq6580 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1009 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq345 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 7 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_1_6_us r 0 h19)
    (cut3_7_6_us r 1 h12)
    (cut3_8_6_7s r h6)
    (cut3_6_z_8s r 6 h11)
    (cut0_3_z_6s r 3 h22)
    (cut0_1_z_us r 3 0 h32)
    (cut0_7_z_us r 3 1 h26)
    (cut0_8_z_7s r 3 h16)
    (cut0_6_z_8s r 3 h18)
    (cut1_3_z_6s r 0 h20)
    (cut1_0_z_us r 0 3 h35)
    (cut1_7_z_us r 0 1 h25)
    (cut1_8_z_7s r 0 h15)
    (cut1_6_z_8s r 0 h14)
    (cut7_3_z_us r 1 6 h29)
    (cut7_0_z_us r 1 3 h34)
    (cut7_1_z_us r 1 0 h31)
    (cut7_8_z_us r 1 7 h23)
    (cut7_6_z_8s r 1 h7)
    (cut8_3_z_us r 7 6 h28)
    (cut8_0_z_us r 7 3 h33)
    (cut8_1_z_us r 7 0 h30)
    (cut8_7_z_us r 7 1 h24)
    (cut8_6_z_us r 7 8 h27)
    (cut6_3_8_us r 6 h10)
    (cut6_0_8_us r 3 h17)
    (cut6_1_8_us r 0 h13)
    (cut6_7_8_us r 1 h8)
    (cut6_8_z_7s r 8 h9)

theorem seed30043 (r : Model) : Yes (asgn r) (seeds 30043) :=
  moveClause r 30043 (sparseMask 0x6900d1018f01aa01c0020102af02c202d404d804ea07cb07df084a0856087308ee08f609050969096e09e109e90a373097309d317d317f318f319331b731ef327732793293379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq1083 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6634 r) rfl
  let h16 := neg h (eq6522 r) rfl
  let h17 := neg h (eq6519 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq354 r) rfl
  let h28 := pos h (eq363 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq1144 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 1 7 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_8_us r 3 h16)
    (cut3_1_8_us r 0 h12)
    (cut3_7_8_us r 1 h9)
    (cut3_9_8_7s r h6)
    (cut3_8_z_9s r 8 h7)
    (cut0_3_z_8s r 3 h17)
    (cut0_1_z_us r 3 0 h22)
    (cut0_7_z_us r 3 1 h20)
    (cut0_9_z_7s r 3 h15)
    (cut0_8_z_9s r 3 h11)
    (cut1_3_z_8s r 0 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h19)
    (cut1_9_z_7s r 0 h14)
    (cut1_8_z_9s r 0 h10)
    (cut7_3_z_8s r 1 h8)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_9_z_us r 1 7 h18)
    (cut7_8_z_9p r 1 h33)
    (cut9_3_z_up r 7 8 h30)
    (cut9_0_z_up r 7 3 h26)
    (cut9_1_z_up r 7 0 h28)
    (cut9_7_z_up r 7 1 h32)
    (cut9_8_z_up r 7 9 h34)
    (cut8_3_9_up r 8 h29)
    (cut8_0_9_up r 3 h25)
    (cut8_1_9_up r 0 h27)
    (cut8_7_9_up r 1 h31)
    (cut8_9_z_up r 9 7 h35)

theorem seed30044 (r : Model) : Yes (asgn r) (seeds 30044) :=
  moveClause r 30044 (sparseMask 0x6900d1018f01a6020102af02c004d607cb07df0848087908ec097909cd09d009e109e90a373097309d31873189318f319331bf32233277327932ab37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6639 r) rfl
  let h16 := neg h (eq6522 r) rfl
  let h17 := neg h (eq6519 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  let h25 := pos h (eq212 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 1 7 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_8_us r 3 h16)
    (cut3_1_8_us r 0 h12)
    (cut3_7_8_us r 1 h9)
    (cut3_10_8_7s r h6)
    (cut3_8_z_10s r 8 h7)
    (cut0_3_z_8s r 3 h17)
    (cut0_1_z_us r 3 0 h22)
    (cut0_7_z_us r 3 1 h20)
    (cut0_10_z_7s r 3 h15)
    (cut0_8_z_10s r 3 h11)
    (cut1_3_z_8s r 0 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h19)
    (cut1_10_z_7s r 0 h14)
    (cut1_8_z_10s r 0 h10)
    (cut7_3_z_8s r 1 h8)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h21)
    (cut7_10_z_us r 1 7 h18)
    (cut7_8_z_10p r 1 h29)
    (cut10_3_z_up r 7 8)
    (cut10_0_z_up r 7 3)
    (cut10_1_z_up r 7 0)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h27)
    (cut8_0_10_up r 3 h25)
    (cut8_1_10_up r 0 h26)
    (cut8_7_10_up r 1 h28)
    (cut8_10_z_up r 10 7 h30)

theorem seed30045 (r : Model) : Yes (asgn r) (seeds 30045) :=
  moveClause r 30045 (sparseMask 0x6900c9016d01ab0201029902c304af04d9061506c106e70791087d088f08d508e309e109e90a41307f308530e130e330f330fb31113115319f31a33233324b3363336536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7297 r) rfl
  let h7 := neg h (eq7296 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6569 r) rfl
  let h17 := neg h (eq6565 r) rfl
  let h18 := neg h (eq6557 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1139 r) rfl
  let h23 := neg h (eq1132 r) rfl
  let h24 := neg h (eq1097 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq866 r) rfl
  let h28 := neg h (eq622 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 0 1 8 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_1_6_us r 0 h14)
    (cut3_8_6_us r 1 h10)
    (cut3_5_6_8s r h7)
    (cut3_6_z_5s r 6 h11)
    (cut0_3_z_6s r 3 h21)
    (cut0_1_z_us r 3 0 h32)
    (cut0_8_z_us r 3 1 h25)
    (cut0_5_z_8s r 3 h17)
    (cut0_6_z_5s r 3 h19)
    (cut1_3_z_6s r 0 h15)
    (cut1_0_z_us r 0 3 h35)
    (cut1_8_z_us r 0 1 h24)
    (cut1_5_z_8s r 0 h13)
    (cut1_6_z_5s r 0 h18)
    (cut8_3_z_us r 1 6 h28)
    (cut8_0_z_us r 1 3 h33)
    (cut8_1_z_us r 1 0 h30)
    (cut8_5_z_us r 1 8 h27)
    (cut8_6_z_us r 1 5 h26)
    (cut5_3_8_6s r h6)
    (cut5_0_8_us r 3 h16)
    (cut5_1_8_us r 0 h12)
    (cut5_8_z_us r 8 1 h23)
    (cut5_6_8_us r 5 h9)
    (cut6_3_z_us r 5 6 h29)
    (cut6_0_z_us r 5 3 h34)
    (cut6_1_z_us r 5 0 h31)
    (cut6_8_z_us r 5 1 h22)
    (cut6_5_z_8s r 5 h8)

theorem seed30046 (r : Model) : Yes (asgn r) (seeds 30046) :=
  moveClause r 30046 (sparseMask 0x6900cd01ab01c0020102c302d404d904ea07c1084a0856087d088f08ee08f609090968096e09e109e90a41308b309131513155317b318331b931bb31e731eb3261328f3291379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6664 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq6614 r) rfl
  let h17 := neg h (eq6612 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq258 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq54 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq363 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 1 8 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_1_7_us r 0 h16)
    (cut3_8_7_us r 1 h9)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h8)
    (cut0_3_z_7s r 3 h19)
    (cut0_1_z_us r 3 0 h24)
    (cut0_8_z_us r 3 1 h21)
    (cut0_9_z_8s r 3 h13)
    (cut0_7_z_9s r 3 h15)
    (cut1_3_z_7s r 0 h17)
    (cut1_0_z_us r 0 3 h26)
    (cut1_8_z_us r 0 1 h20)
    (cut1_9_z_8s r 0 h12)
    (cut1_7_z_9s r 0 h11)
    (cut8_3_z_us r 1 7 h22)
    (cut8_0_z_us r 1 3 h25)
    (cut8_1_z_us r 1 0 h23)
    (cut8_9_z_up r 1 8 h35)
    (cut8_7_z_9p r 1 h30)
    (cut9_3_z_up r 8 7 h29)
    (cut9_0_z_up r 8 3 h27)
    (cut9_1_z_up r 8 0 h28)
    (cut9_8_z_up r 8 1 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_3_9_us r 7 h7)
    (cut7_0_9_us r 3 h14)
    (cut7_1_9_us r 0 h10)
    (cut7_8_9_up r 1 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed30047 (r : Model) : Yes (asgn r) (seeds 30047) :=
  moveClause r 30047 (sparseMask 0x6900d501ab020102c304d8087d088f090f097d09d009e109e90a4130a330a931c131c331c731cb31f33227329332ad3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq1161 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq6668 r) rfl
  let h15 := neg h (eq6528 r) rfl
  let h16 := neg h (eq6525 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq258 r) rfl
  let h21 := neg h (eq215 r) rfl
  let h22 := neg h (eq54 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 1 8 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_9_us r 3 h15)
    (cut3_1_9_us r 0 h11)
    (cut3_8_9_us r 1 h8)
    (cut3_10_9_8s r h6)
    (cut3_9_z_10s r 9 h7)
    (cut0_3_z_9s r 3 h16)
    (cut0_1_z_us r 3 0 h20)
    (cut0_8_z_us r 3 1 h18)
    (cut0_10_z_8s r 3 h14)
    (cut0_9_z_10s r 3 h10)
    (cut1_3_z_9s r 0 h12)
    (cut1_0_z_us r 0 3 h22)
    (cut1_8_z_us r 0 1 h17)
    (cut1_10_z_8s r 0 h13)
    (cut1_9_z_10s r 0 h9)
    (cut8_3_z_9p r 1 h23)
    (cut8_0_z_us r 1 3 h21)
    (cut8_1_z_us r 1 0 h19)
    (cut8_10_z_up r 1 8 h24)
    (cut8_9_z_10p r 1)
    (cut10_3_z_up r 8 9)
    (cut10_0_z_up r 8 3)
    (cut10_1_z_up r 8 0)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_0_10_up r 3)
    (cut9_1_10_up r 0)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)

theorem seed30048 (r : Model) : Yes (asgn r) (seeds 30048) :=
  moveClause r 30048 (sparseMask 0xa300c90145018f0315038f03bd04c50625065506af06ed078107b1082d083d09e90a5d0a8b307f308530eb30ef3113311731293131316b316f32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7159 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq6563 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq812 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq457 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 5 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_2_6_us r 0 h17)
    (cut3_5_6_us r 2 h12)
    (cut3_7_6_5s r h6)
    (cut3_6_z_7s r 6 h10)
    (cut0_3_z_6s r 3 h22)
    (cut0_2_z_us r 3 0 h32)
    (cut0_5_z_us r 3 2 h28)
    (cut0_7_z_5s r 3 h20)
    (cut0_6_z_7s r 3 h16)
    (cut2_3_z_6s r 0 h18)
    (cut2_0_z_us r 0 3 h35)
    (cut2_5_z_us r 0 2 h27)
    (cut2_7_z_5s r 0 h19)
    (cut2_6_z_7s r 0 h14)
    (cut5_3_z_6s r 2 h11)
    (cut5_0_z_us r 2 3 h34)
    (cut5_2_z_us r 2 0 h31)
    (cut5_7_z_us r 2 5 h24)
    (cut5_6_z_7s r 2 h8)
    (cut7_3_z_us r 5 6 h29)
    (cut7_0_z_us r 5 3 h33)
    (cut7_2_z_us r 5 0 h30)
    (cut7_5_z_us r 5 2 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_3_7_us r 6 h9)
    (cut6_0_7_us r 3 h15)
    (cut6_2_7_us r 0 h13)
    (cut6_5_7_us r 2 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed30049 (r : Model) : Yes (asgn r) (seeds 30049) :=
  moveClause r 30049 (sparseMask 0xa300cd014501c00315038f03e204ea0625065506d007c1085608fd0957096909e90a5d0a8b308b309130ff310331533157317b318331e931ed3259325b328f3291337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7167 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6688 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6633 r) rfl
  let h17 := neg h (eq6615 r) rfl
  let h18 := neg h (eq6613 r) rfl
  let h19 := neg h (eq6573 r) rfl
  let h20 := neg h (eq6571 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1197 r) rfl
  let h25 := neg h (eq812 r) rfl
  let h26 := neg h (eq788 r) rfl
  let h27 := neg h (eq457 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq164 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 0 2 5 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h21)
    (cut3_2_7_us r 0 h17)
    (cut3_5_7_us r 2 h12)
    (cut3_9_7_5s r h6)
    (cut3_7_z_9s r 7 h10)
    (cut0_3_z_7s r 3 h22)
    (cut0_2_z_us r 3 0 h28)
    (cut0_5_z_us r 3 2 h26)
    (cut0_9_z_5s r 3 h20)
    (cut0_7_z_9s r 3 h16)
    (cut2_3_z_7s r 0 h18)
    (cut2_0_z_us r 0 3 h30)
    (cut2_5_z_us r 0 2 h25)
    (cut2_9_z_5s r 0 h19)
    (cut2_7_z_9s r 0 h14)
    (cut5_3_z_7s r 2 h11)
    (cut5_0_z_us r 2 3 h29)
    (cut5_2_z_us r 2 0 h27)
    (cut5_9_z_us r 2 5 h24)
    (cut5_7_z_9s r 2 h8)
    (cut9_3_z_up r 5 7 h33)
    (cut9_0_z_up r 5 3 h31)
    (cut9_2_z_up r 5 0 h32)
    (cut9_5_z_up r 5 2 h34)
    (cut9_7_z_up r 5 9 h35)
    (cut7_3_9_us r 7 h9)
    (cut7_0_9_us r 3 h15)
    (cut7_2_9_us r 0 h13)
    (cut7_5_9_us r 2 h7)
    (cut7_9_z_us r 9 5 h23)

theorem seed30050 (r : Model) : Yes (asgn r) (seeds 30050) :=
  moveClause r 30050 (sparseMask 0xa300cd016d018f031503a703bd04c50609069b06af0703072f076f078107b1083d09e90a5d0a97308b309130df30e730eb30ef31233127315331573235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq6561 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq6516 r) rfl
  let h21 := neg h (eq6513 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq962 r) rfl
  let h24 := neg h (eq953 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq847 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 6 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_7_us r 3 h20)
    (cut3_2_7_us r 0 h12)
    (cut3_6_7_us r 2 h10)
    (cut3_5_7_6s r h7)
    (cut3_7_z_5s r 7 h11)
    (cut0_3_z_7s r 3 h21)
    (cut0_2_z_us r 3 0 h32)
    (cut0_6_z_us r 3 2 h26)
    (cut0_5_z_6s r 3 h19)
    (cut0_7_z_5s r 3 h17)
    (cut2_3_z_7s r 0 h13)
    (cut2_0_z_us r 0 3 h35)
    (cut2_6_z_us r 0 2 h25)
    (cut2_5_z_6s r 0 h15)
    (cut2_7_z_5s r 0 h16)
    (cut6_3_z_7s r 2 h9)
    (cut6_0_z_us r 2 3 h34)
    (cut6_2_z_us r 2 0 h31)
    (cut6_5_z_us r 2 6 h28)
    (cut6_7_z_us r 2 5 h22)
    (cut5_3_6_7s r h6)
    (cut5_0_6_us r 3 h18)
    (cut5_2_6_us r 0 h14)
    (cut5_6_z_us r 6 2 h24)
    (cut5_7_6_us r 5 h8)
    (cut7_3_z_us r 5 7 h29)
    (cut7_0_z_us r 5 3 h33)
    (cut7_2_z_us r 5 0 h30)
    (cut7_6_z_us r 5 2 h23)
    (cut7_5_z_us r 5 6 h27)

theorem seed30051 (r : Model) : Yes (asgn r) (seeds 30051) :=
  moveClause r 30051 (sparseMask 0xa300c5016d018f031503a703bd04af04c5060f06af0703072f078107b5083d09e90a5d0a973073307930d130d530e930f1312b312f3163316732333259325b3341335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7159 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6725 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq6593 r) rfl
  let h17 := neg h (eq6564 r) rfl
  let h18 := neg h (eq6560 r) rfl
  let h19 := neg h (eq6550 r) rfl
  let h20 := neg h (eq6548 r) rfl
  let h21 := neg h (eq6504 r) rfl
  let h22 := neg h (eq6501 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq962 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 6 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_5_us r 3 h21)
    (cut3_2_5_us r 0 h19)
    (cut3_6_5_us r 2 h12)
    (cut3_7_5_6s r h6)
    (cut3_5_z_7s r 5 h11)
    (cut0_3_z_5s r 3 h22)
    (cut0_2_z_us r 3 0 h32)
    (cut0_6_z_us r 3 2 h26)
    (cut0_7_z_6s r 3 h16)
    (cut0_5_z_7s r 3 h18)
    (cut2_3_z_5s r 0 h20)
    (cut2_0_z_us r 0 3 h35)
    (cut2_6_z_us r 0 2 h25)
    (cut2_7_z_6s r 0 h15)
    (cut2_5_z_7s r 0 h14)
    (cut6_3_z_us r 2 5 h29)
    (cut6_0_z_us r 2 3 h34)
    (cut6_2_z_us r 2 0 h31)
    (cut6_7_z_us r 2 6 h23)
    (cut6_5_z_7s r 2 h7)
    (cut7_3_z_us r 6 5 h28)
    (cut7_0_z_us r 6 3 h33)
    (cut7_2_z_us r 6 0 h30)
    (cut7_6_z_us r 6 2 h24)
    (cut7_5_z_us r 6 7 h27)
    (cut5_3_7_us r 5 h10)
    (cut5_0_7_us r 3 h17)
    (cut5_2_7_us r 0 h13)
    (cut5_6_7_us r 2 h8)
    (cut5_7_z_6s r 7 h9)

theorem seed30052 (r : Model) : Yes (asgn r) (seeds 30052) :=
  moveClause r 30052 (sparseMask 0xa300cd016d031503a70703072f07c7097509c709cd09e90a5d0a97308b30913149314d315331573185318d321d3221325d325f32a732a93407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6642 r) rfl
  let h16 := neg h (eq6638 r) rfl
  let h17 := neg h (eq6615 r) rfl
  let h18 := neg h (eq6613 r) rfl
  let h19 := neg h (eq6610 r) rfl
  let h20 := neg h (eq6608 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq921 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq469 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 6 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h21)
    (cut3_2_7_us r 0 h17)
    (cut3_6_7_us r 2 h12)
    (cut3_10_7_6s r h6)
    (cut3_7_z_10s r 7 h10)
    (cut0_3_z_7s r 3 h22)
    (cut0_2_z_us r 3 0 h28)
    (cut0_6_z_us r 3 2 h26)
    (cut0_10_z_6s r 3 h20)
    (cut0_7_z_10s r 3 h16)
    (cut2_3_z_7s r 0 h18)
    (cut2_0_z_us r 0 3 h30)
    (cut2_6_z_us r 0 2 h25)
    (cut2_10_z_6s r 0 h19)
    (cut2_7_z_10s r 0 h14)
    (cut6_3_z_7s r 2 h11)
    (cut6_0_z_us r 2 3 h29)
    (cut6_2_z_us r 2 0 h27)
    (cut6_10_z_us r 2 6 h24)
    (cut6_7_z_10s r 2 h8)
    (cut10_3_z_up r 6 7)
    (cut10_0_z_up r 6 3)
    (cut10_2_z_up r 6 0)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut7_3_10_us r 7 h9)
    (cut7_0_10_us r 3 h15)
    (cut7_2_10_us r 0 h13)
    (cut7_6_10_us r 2 h7)
    (cut7_10_z_us r 10 6 h23)

theorem seed30053 (r : Model) : Yes (asgn r) (seeds 30053) :=
  moveClause r 30053 (sparseMask 0xa300c9016d018f031503a703bd04af04c5060f06af06e7078107cb07f3082d083d09e90a5d0aa1307f308530e130e530e930f131133117316331673233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq885 r) rfl
  let h6 := neg h (eq7290 r) rfl
  let h7 := neg h (eq7289 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6564 r) rfl
  let h17 := neg h (eq6560 r) rfl
  let h18 := neg h (eq6558 r) rfl
  let h19 := neg h (eq6556 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1056 r) rfl
  let h23 := neg h (eq1048 r) rfl
  let h24 := neg h (eq1019 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq962 r) rfl
  let h27 := neg h (eq857 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq601 r) rfl
  let h30 := neg h (eq480 r) rfl
  let h31 := neg h (eq469 r) rfl
  let h32 := neg h (eq396 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 7 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_2_6_us r 0 h14)
    (cut3_7_6_us r 2 h10)
    (cut3_5_6_7s r h7)
    (cut3_6_z_5s r 6 h11)
    (cut0_3_z_6s r 3 h21)
    (cut0_2_z_us r 3 0 h32)
    (cut0_7_z_us r 3 2 h25)
    (cut0_5_z_7s r 3 h17)
    (cut0_6_z_5s r 3 h19)
    (cut2_3_z_6s r 0 h15)
    (cut2_0_z_us r 0 3 h35)
    (cut2_7_z_us r 0 2 h24)
    (cut2_5_z_7s r 0 h13)
    (cut2_6_z_5s r 0 h18)
    (cut7_3_z_us r 2 6 h28)
    (cut7_0_z_us r 2 3 h33)
    (cut7_2_z_us r 2 0 h30)
    (cut7_5_z_us r 2 7 h27)
    (cut7_6_z_us r 2 5 h26)
    (cut5_3_7_6s r h6)
    (cut5_0_7_us r 3 h16)
    (cut5_2_7_us r 0 h12)
    (cut5_7_z_us r 7 2 h23)
    (cut5_6_7_us r 5 h9)
    (cut6_3_z_us r 5 6 h29)
    (cut6_0_z_us r 5 3 h34)
    (cut6_2_z_us r 5 0 h31)
    (cut6_7_z_us r 5 2 h22)
    (cut6_5_z_7s r 5 h8)

theorem seed30054 (r : Model) : Yes (asgn r) (seeds 30054) :=
  moveClause r 30054 (sparseMask 0xa300c9018f01c0031503bd03e204c504ea06f9079e07cb07f308560905096909e90a5d0aa1307f308531133117313d3145317d318131e131e53249328b328d33e333f933fb36a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq6634 r) rfl
  let h17 := neg h (eq6606 r) rfl
  let h18 := neg h (eq6602 r) rfl
  let h19 := neg h (eq6583 r) rfl
  let h20 := neg h (eq6581 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1206 r) rfl
  let h24 := neg h (eq1019 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq480 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 0 2 7 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_2_6_us r 0 h19)
    (cut3_7_6_us r 2 h12)
    (cut3_9_6_7s r h6)
    (cut3_6_z_9s r 6 h11)
    (cut0_3_z_6s r 3 h22)
    (cut0_2_z_us r 3 0 h28)
    (cut0_7_z_us r 3 2 h25)
    (cut0_9_z_7s r 3 h16)
    (cut0_6_z_9s r 3 h18)
    (cut2_3_z_6s r 0 h20)
    (cut2_0_z_us r 0 3 h30)
    (cut2_7_z_us r 0 2 h24)
    (cut2_9_z_7s r 0 h15)
    (cut2_6_z_9s r 0 h14)
    (cut7_3_z_us r 2 6 h26)
    (cut7_0_z_us r 2 3 h29)
    (cut7_2_z_us r 2 0 h27)
    (cut7_9_z_us r 2 7 h23)
    (cut7_6_z_9s r 2 h7)
    (cut9_3_z_up r 7 6 h33)
    (cut9_0_z_up r 7 3 h31)
    (cut9_2_z_up r 7 0 h32)
    (cut9_7_z_up r 7 2 h35)
    (cut9_6_z_up r 7 9 h34)
    (cut6_3_9_us r 6 h10)
    (cut6_0_9_us r 3 h17)
    (cut6_2_9_us r 0 h13)
    (cut6_7_9_us r 2 h8)
    (cut6_9_z_7s r 9 h9)

theorem seed30055 (r : Model) : Yes (asgn r) (seeds 30055) :=
  moveClause r 30055 (sparseMask 0xa300c9018f031503bd04c506ff07cb07f3097909cd09e90a5d0aa1307f3085311331173147314f3187318b32153219324932a332a533e73407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq6639 r) rfl
  let h17 := neg h (eq6611 r) rfl
  let h18 := neg h (eq6607 r) rfl
  let h19 := neg h (eq6583 r) rfl
  let h20 := neg h (eq6581 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1019 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq480 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq83 r) rfl
  sixTest r.q 3 0 2 7 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_2_6_us r 0 h19)
    (cut3_7_6_us r 2 h12)
    (cut3_10_6_7s r h6)
    (cut3_6_z_10s r 6 h11)
    (cut0_3_z_6s r 3 h22)
    (cut0_2_z_us r 3 0 h28)
    (cut0_7_z_us r 3 2 h25)
    (cut0_10_z_7s r 3 h16)
    (cut0_6_z_10s r 3 h18)
    (cut2_3_z_6s r 0 h20)
    (cut2_0_z_us r 0 3 h30)
    (cut2_7_z_us r 0 2 h24)
    (cut2_10_z_7s r 0 h15)
    (cut2_6_z_10s r 0 h14)
    (cut7_3_z_us r 2 6 h26)
    (cut7_0_z_us r 2 3 h29)
    (cut7_2_z_us r 2 0 h27)
    (cut7_10_z_us r 2 7 h23)
    (cut7_6_z_10s r 2 h7)
    (cut10_3_z_up r 7 6)
    (cut10_0_z_up r 7 3)
    (cut10_2_z_up r 7 0)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut6_3_10_us r 6 h10)
    (cut6_0_10_us r 3 h17)
    (cut6_2_10_us r 0 h13)
    (cut6_7_10_us r 2 h8)
    (cut6_10_z_7s r 10 h9)

theorem seed30056 (r : Model) : Yes (asgn r) (seeds 30056) :=
  moveClause r 30056 (sparseMask 0xa300cd018f01c0031503bd03e204c504ea061b06d007b108560913092f0957096909e90a5d0aaf308b309130eb30ef30fd31053153315731d931dd32353263337d337f37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq986 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq6574 r) rfl
  let h17 := neg h (eq6570 r) rfl
  let h18 := neg h (eq6563 r) rfl
  let h19 := neg h (eq6561 r) rfl
  let h20 := neg h (eq6516 r) rfl
  let h21 := neg h (eq6513 r) rfl
  let h22 := neg h (eq1206 r) rfl
  let h23 := neg h (eq1197 r) rfl
  let h24 := neg h (eq1177 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := neg h (eq612 r) rfl
  let h27 := neg h (eq480 r) rfl
  let h28 := neg h (eq396 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq83 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 0 2 9 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_7_us r 3 h20)
    (cut3_2_7_us r 0 h14)
    (cut3_9_7_us r 2 h10)
    (cut3_5_7_9s r h7)
    (cut3_7_z_5s r 7 h11)
    (cut0_3_z_7s r 3 h21)
    (cut0_2_z_us r 3 0 h28)
    (cut0_9_z_us r 3 2 h25)
    (cut0_5_z_9s r 3 h17)
    (cut0_7_z_5s r 3 h19)
    (cut2_3_z_7s r 0 h15)
    (cut2_0_z_us r 0 3 h30)
    (cut2_9_z_us r 0 2 h24)
    (cut2_5_z_9s r 0 h13)
    (cut2_7_z_5s r 0 h18)
    (cut9_3_z_up r 2 7 h33)
    (cut9_0_z_up r 2 3 h31)
    (cut9_2_z_up r 2 0 h32)
    (cut9_5_z_up r 2 9 h34)
    (cut9_7_z_up r 2 5 h35)
    (cut5_3_9_7s r h6)
    (cut5_0_9_us r 3 h16)
    (cut5_2_9_us r 0 h12)
    (cut5_9_z_us r 9 2 h23)
    (cut5_7_9_us r 5 h9)
    (cut7_3_z_us r 5 7 h26)
    (cut7_0_z_us r 5 3 h29)
    (cut7_2_z_us r 5 0 h27)
    (cut7_9_z_us r 5 2 h22)
    (cut7_5_z_9s r 5 h8)

theorem seed30057 (r : Model) : Yes (asgn r) (seeds 30057) :=
  moveClause r 30057 (sparseMask 0xcd0117016d052b05b10703075b07c7097509c709cd09e90b230b59308b309131493185318d32553257325d325f32a732a932c332fb32fd3407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6783 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6743 r) rfl
  let h17 := neg h (eq6742 r) rfl
  let h18 := neg h (eq6642 r) rfl
  let h19 := neg h (eq6638 r) rfl
  let h20 := neg h (eq6608 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1253 r) rfl
  let h25 := neg h (eq943 r) rfl
  let h26 := neg h (eq899 r) rfl
  let h27 := neg h (eq730 r) rfl
  let h28 := neg h (eq663 r) rfl
  let h29 := neg h (eq184 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 0 4 6 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h21)
    (cut3_4_7_us r 0 h17)
    (cut3_6_7_us r 4 h15)
    (cut3_10_7_6s r h6)
    (cut3_7_z_10s r 7 h13)
    (cut0_3_z_7s r 3 h22)
    (cut0_4_z_us r 3 0 h28)
    (cut0_6_z_us r 3 4 h26)
    (cut0_10_z_6s r 3 h20)
    (cut0_7_z_10s r 3 h19)
    (cut4_3_z_7s r 0 h16)
    (cut4_0_z_us r 0 3 h30)
    (cut4_6_z_us r 0 4 h25)
    (cut4_10_z_6s r 0 h11)
    (cut4_7_z_10s r 0 h10)
    (cut6_3_z_7s r 4 h14)
    (cut6_0_z_us r 4 3 h29)
    (cut6_4_z_us r 4 0 h27)
    (cut6_10_z_us r 4 6 h24)
    (cut6_7_z_10s r 4 h8)
    (cut10_3_z_up r 6 7)
    (cut10_0_z_up r 6 3)
    (cut10_4_z_up r 6 0)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut7_3_10_us r 7 h12)
    (cut7_0_10_us r 3 h18)
    (cut7_4_10_us r 0 h9)
    (cut7_6_10_us r 4 h7)
    (cut7_10_z_us r 10 6 h23)

theorem seed30058 (r : Model) : Yes (asgn r) (seeds 30058) :=
  moveClause r 30058 (sparseMask 0xc90117018f01ab04c504d9052b05c705db06f3079107cb081b084b086d08ef09e90b230b63307f30853133313b31733241324332493273327532cd32d732d933df33eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7291 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6757 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6629 r) rfl
  let h19 := neg h (eq6601 r) rfl
  let h20 := neg h (eq6597 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1063 r) rfl
  let h25 := neg h (eq1039 r) rfl
  let h26 := neg h (eq999 r) rfl
  let h27 := neg h (eq970 r) rfl
  let h28 := neg h (eq751 r) rfl
  let h29 := neg h (eq741 r) rfl
  let h30 := neg h (eq663 r) rfl
  let h31 := neg h (eq622 r) rfl
  let h32 := neg h (eq612 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq201 r) rfl
  let h35 := neg h (eq141 r) rfl
  sixTest r.q 3 0 4 7 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_4_6_us r 0 h17)
    (cut3_7_6_us r 4 h15)
    (cut3_8_6_7s r h6)
    (cut3_6_z_8s r 6 h14)
    (cut0_3_z_6s r 3 h22)
    (cut0_4_z_us r 3 0 h30)
    (cut0_7_z_us r 3 4 h26)
    (cut0_8_z_7s r 3 h18)
    (cut0_6_z_8s r 3 h20)
    (cut4_3_z_6s r 0 h16)
    (cut4_0_z_us r 0 3 h35)
    (cut4_7_z_us r 0 4 h25)
    (cut4_8_z_7s r 0 h12)
    (cut4_6_z_8s r 0 h11)
    (cut7_3_z_us r 4 6 h32)
    (cut7_0_z_us r 4 3 h34)
    (cut7_4_z_us r 4 0 h29)
    (cut7_8_z_us r 4 7 h23)
    (cut7_6_z_8s r 4 h7)
    (cut8_3_z_us r 7 6 h31)
    (cut8_0_z_us r 7 3 h33)
    (cut8_4_z_us r 7 0 h28)
    (cut8_7_z_us r 7 4 h24)
    (cut8_6_z_us r 7 8 h27)
    (cut6_3_8_us r 6 h13)
    (cut6_0_8_us r 3 h19)
    (cut6_4_8_us r 0 h10)
    (cut6_7_8_us r 4 h8)
    (cut6_8_z_7s r 8 h9)

theorem seed30059 (r : Model) : Yes (asgn r) (seeds 30059) :=
  moveClause r 30059 (sparseMask 0xc90117018f04c5052b05c706ff07cb081b097909cd09e90b230b63307f30853147314f318732413243324932a332a532d132f732f933e73407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq6733 r) rfl
  let h17 := neg h (eq6732 r) rfl
  let h18 := neg h (eq6639 r) rfl
  let h19 := neg h (eq6611 r) rfl
  let h20 := neg h (eq6607 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1256 r) rfl
  let h24 := neg h (eq1039 r) rfl
  let h25 := neg h (eq999 r) rfl
  let h26 := neg h (eq741 r) rfl
  let h27 := neg h (eq663 r) rfl
  let h28 := neg h (eq612 r) rfl
  let h29 := neg h (eq201 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 0 4 7 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h21)
    (cut3_4_6_us r 0 h17)
    (cut3_7_6_us r 4 h15)
    (cut3_10_6_7s r h6)
    (cut3_6_z_10s r 6 h14)
    (cut0_3_z_6s r 3 h22)
    (cut0_4_z_us r 3 0 h27)
    (cut0_7_z_us r 3 4 h25)
    (cut0_10_z_7s r 3 h18)
    (cut0_6_z_10s r 3 h20)
    (cut4_3_z_6s r 0 h16)
    (cut4_0_z_us r 0 3 h30)
    (cut4_7_z_us r 0 4 h24)
    (cut4_10_z_7s r 0 h12)
    (cut4_6_z_10s r 0 h11)
    (cut7_3_z_us r 4 6 h28)
    (cut7_0_z_us r 4 3 h29)
    (cut7_4_z_us r 4 0 h26)
    (cut7_10_z_us r 4 7 h23)
    (cut7_6_z_10s r 4 h7)
    (cut10_3_z_up r 7 6)
    (cut10_0_z_up r 7 3)
    (cut10_4_z_up r 7 0)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_3_10_us r 6 h13)
    (cut6_0_10_us r 3 h19)
    (cut6_4_10_us r 0 h10)
    (cut6_7_10_us r 4 h8)
    (cut6_10_z_7s r 10 h9)

theorem seed30060 (r : Model) : Yes (asgn r) (seeds 30060) :=
  moveClause r 30060 (sparseMask 0xcd011701ab01c004d904ea052b05db05ec07c1084a0856087d08c508ee08f609090968096e09e90b230b6b308b3091317b318331b9325532573261328f329132df32eb32ed379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7419 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6664 r) rfl
  let h16 := neg h (eq6637 r) rfl
  let h17 := neg h (eq6633 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq630 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 4 8 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_8_7_us r 4 h12)
    (cut3_9_7_8s r h6)
    (cut3_7_z_9s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h23)
    (cut0_8_z_us r 3 4 h21)
    (cut0_9_z_8s r 3 h15)
    (cut0_7_z_9s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h26)
    (cut4_8_z_us r 0 4 h20)
    (cut4_9_z_8s r 0 h9)
    (cut4_7_z_9s r 0 h8)
    (cut8_3_z_us r 4 7 h24)
    (cut8_0_z_us r 4 3 h25)
    (cut8_4_z_us r 4 0 h22)
    (cut8_9_z_up r 4 8 h35)
    (cut8_7_z_9p r 4 h30)
    (cut9_3_z_up r 8 7 h28)
    (cut9_0_z_up r 8 3 h27)
    (cut9_4_z_up r 8 0 h29)
    (cut9_8_z_up r 8 4 h33)
    (cut9_7_z_up r 8 9 h31)
    (cut7_3_9_us r 7 h10)
    (cut7_0_9_us r 3 h16)
    (cut7_4_9_us r 0 h7)
    (cut7_8_9_up r 4 h32)
    (cut7_9_z_8p r 9 h34)

theorem seed30061 (r : Model) : Yes (asgn r) (seeds 30061) :=
  moveClause r 30061 (sparseMask 0xc9011701ab04d9052b05db06ff078e087d08c5097d09d009e90b230b6b307f30853147314f31c132413243324b32a332a532e132f732f933f5340d36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6668 r) rfl
  let h18 := neg h (eq6611 r) rfl
  let h19 := neg h (eq6607 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1124 r) rfl
  let h23 := neg h (eq1088 r) rfl
  let h24 := neg h (eq751 r) rfl
  let h25 := neg h (eq663 r) rfl
  let h26 := neg h (eq622 r) rfl
  let h27 := neg h (eq215 r) rfl
  let h28 := neg h (eq141 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 4 8 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_4_6_us r 0 h16)
    (cut3_8_6_us r 4 h14)
    (cut3_10_6_8s r h6)
    (cut3_6_z_10s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_4_z_us r 3 0 h25)
    (cut0_8_z_us r 3 4 h23)
    (cut0_10_z_8s r 3 h17)
    (cut0_6_z_10s r 3 h19)
    (cut4_3_z_6s r 0 h15)
    (cut4_0_z_us r 0 3 h28)
    (cut4_8_z_us r 0 4 h22)
    (cut4_10_z_8s r 0 h11)
    (cut4_6_z_10s r 0 h10)
    (cut8_3_z_us r 4 6 h26)
    (cut8_0_z_us r 4 3 h27)
    (cut8_4_z_us r 4 0 h24)
    (cut8_10_z_up r 4 8 h30)
    (cut8_6_z_10p r 4 h29)
    (cut10_3_z_up r 8 6)
    (cut10_0_z_up r 8 3)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut6_3_10_us r 6 h12)
    (cut6_0_10_us r 3 h18)
    (cut6_4_10_us r 0 h9)
    (cut6_8_10_us r 4 h7)
    (cut6_10_z_8s r 10 h8)

theorem seed30062 (r : Model) : Yes (asgn r) (seeds 30062) :=
  moveClause r 30062 (sparseMask 0xcd011701ab04d9052b05db07c70848087d08c508ec097d09cc09d009e90b230b6b308b30913185318d31c132553257326132a732a932e132fb32fd37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6668 r) rfl
  let h16 := neg h (eq6642 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1088 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq663 r) rfl
  let h24 := neg h (eq622 r) rfl
  let h25 := neg h (eq215 r) rfl
  let h26 := neg h (eq141 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 4 8 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_8_7_us r 4 h12)
    (cut3_10_7_8s r h6)
    (cut3_7_z_10s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h23)
    (cut0_8_z_us r 3 4 h21)
    (cut0_10_z_8s r 3 h15)
    (cut0_7_z_10s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h26)
    (cut4_8_z_us r 0 4 h20)
    (cut4_10_z_8s r 0 h9)
    (cut4_7_z_10s r 0 h8)
    (cut8_3_z_us r 4 7 h24)
    (cut8_0_z_us r 4 3 h25)
    (cut8_4_z_us r 4 0 h22)
    (cut8_10_z_up r 4 8 h30)
    (cut8_7_z_10p r 4 h27)
    (cut10_3_z_up r 8 7)
    (cut10_0_z_up r 8 3)
    (cut10_4_z_up r 8 0)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h10)
    (cut7_0_10_us r 3 h16)
    (cut7_4_10_us r 0 h7)
    (cut7_8_10_up r 4 h28)
    (cut7_10_z_8p r 10 h29)

theorem seed30063 (r : Model) : Yes (asgn r) (seeds 30063) :=
  moveClause r 30063 (sparseMask 0xc5011701c004ea052b05ec060f06d007c108560913094b096909e90b230b713073307930e930f1317b3183322f323132393259325b329132c532c732eb32ed335b337d337f35bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6728 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6637 r) rfl
  let h21 := neg h (eq6633 r) rfl
  let h22 := neg h (eq6564 r) rfl
  let h23 := neg h (eq6560 r) rfl
  let h24 := neg h (eq6504 r) rfl
  let h25 := neg h (eq6501 r) rfl
  let h26 := neg h (eq1206 r) rfl
  let h27 := neg h (eq1191 r) rfl
  let h28 := neg h (eq1163 r) rfl
  let h29 := neg h (eq663 r) rfl
  let h30 := neg h (eq141 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 0 4 9 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_5_us r 3 h24)
    (cut3_4_5_us r 0 h19)
    (cut3_9_5_us r 4 h17)
    (cut3_7_5_9s r h6)
    (cut3_5_z_7s r 5 h16)
    (cut0_3_z_5s r 3 h25)
    (cut0_4_z_us r 3 0 h29)
    (cut0_9_z_us r 3 4 h28)
    (cut0_7_z_9s r 3 h21)
    (cut0_5_z_7s r 3 h23)
    (cut4_3_z_5s r 0 h18)
    (cut4_0_z_us r 0 3 h30)
    (cut4_9_z_us r 0 4 h27)
    (cut4_7_z_9s r 0 h11)
    (cut4_5_z_7s r 0 h13)
    (cut9_3_z_up r 4 5 h32)
    (cut9_0_z_up r 4 3 h31)
    (cut9_4_z_up r 4 0 h33)
    (cut9_7_z_up r 4 9 h35)
    (cut9_5_z_up r 4 7 h34)
    (cut7_3_9_us r 5 h14)
    (cut7_0_9_us r 3 h20)
    (cut7_4_9_us r 0 h10)
    (cut7_9_z_us r 9 4 h26)
    (cut7_5_9_us r 7 h7)
    (cut5_3_7_us r 5 h15)
    (cut5_0_7_us r 3 h22)
    (cut5_4_7_us r 0 h12)
    (cut5_9_7_us r 4 h9)
    (cut5_7_z_9s r 7 h8)

theorem seed30064 (r : Model) : Yes (asgn r) (seeds 30064) :=
  moveClause r 30064 (sparseMask 0xc9011701c004ea052b05ec06ed079e07c108560913094b096909e90b230b71307f308531293131317b318332413243324d325d325f329132c932cb32eb32ed33e333f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7305 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6801 r) rfl
  let h13 := neg h (eq6800 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6738 r) rfl
  let h18 := neg h (eq6733 r) rfl
  let h19 := neg h (eq6732 r) rfl
  let h20 := neg h (eq6637 r) rfl
  let h21 := neg h (eq6633 r) rfl
  let h22 := neg h (eq6596 r) rfl
  let h23 := neg h (eq6592 r) rfl
  let h24 := neg h (eq6510 r) rfl
  let h25 := neg h (eq6507 r) rfl
  let h26 := neg h (eq1206 r) rfl
  let h27 := neg h (eq1191 r) rfl
  let h28 := neg h (eq1163 r) rfl
  let h29 := neg h (eq663 r) rfl
  let h30 := neg h (eq141 r) rfl
  let h31 := pos h (eq225 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq759 r) rfl
  let h34 := pos h (eq976 r) rfl
  let h35 := pos h (eq1068 r) rfl
  sixTest r.q 3 0 4 9 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h24)
    (cut3_4_6_us r 0 h19)
    (cut3_9_6_us r 4 h17)
    (cut3_7_6_9s r h6)
    (cut3_6_z_7s r 6 h16)
    (cut0_3_z_6s r 3 h25)
    (cut0_4_z_us r 3 0 h29)
    (cut0_9_z_us r 3 4 h28)
    (cut0_7_z_9s r 3 h21)
    (cut0_6_z_7s r 3 h23)
    (cut4_3_z_6s r 0 h18)
    (cut4_0_z_us r 0 3 h30)
    (cut4_9_z_us r 0 4 h27)
    (cut4_7_z_9s r 0 h11)
    (cut4_6_z_7s r 0 h13)
    (cut9_3_z_up r 4 6 h32)
    (cut9_0_z_up r 4 3 h31)
    (cut9_4_z_up r 4 0 h33)
    (cut9_7_z_up r 4 9 h35)
    (cut9_6_z_up r 4 7 h34)
    (cut7_3_9_us r 6 h14)
    (cut7_0_9_us r 3 h20)
    (cut7_4_9_us r 0 h10)
    (cut7_9_z_us r 9 4 h26)
    (cut7_6_9_us r 7 h7)
    (cut6_3_7_us r 6 h15)
    (cut6_0_7_us r 3 h22)
    (cut6_4_7_us r 0 h12)
    (cut6_9_7_us r 4 h9)
    (cut6_7_z_9s r 7 h8)

theorem seed30065 (r : Model) : Yes (asgn r) (seeds 30065) :=
  moveClause r 30065 (sparseMask 0xd9011701c004c0052b05ec07c108560913094b0969097909ca09e90b230b7130af30b5317b318331873265329b329d32ad32d132eb32ed38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq1214 r) rfl
  let h6 := neg h (eq7575 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6778 r) rfl
  let h12 := neg h (eq6777 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq6639 r) rfl
  let h15 := neg h (eq6637 r) rfl
  let h16 := neg h (eq6633 r) rfl
  let h17 := neg h (eq6534 r) rfl
  let h18 := neg h (eq6531 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq609 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 3 0 4 9 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨h5.2,h5.1⟩
    (cut3_0_10_us r 3 h17)
    (cut3_4_10_us r 0 h12)
    (cut3_9_10_us r 4 h10)
    (cut3_7_10_9s r h6)
    (cut3_10_z_7s r 10 h13)
    (cut0_3_z_10s r 3 h18)
    (cut0_4_z_us r 3 0 h22)
    (cut0_9_z_us r 3 4 h21)
    (cut0_7_z_9s r 3 h16)
    (cut0_10_z_7s r 3 h14)
    (cut4_3_z_10s r 0 h11)
    (cut4_0_z_us r 0 3 h23)
    (cut4_9_z_us r 0 4 h20)
    (cut4_7_z_9s r 0 h8)
    (cut4_10_z_7s r 0 h9)
    (cut9_3_z_10p r 4)
    (cut9_0_z_up r 4 3 h24)
    (cut9_4_z_up r 4 0 h26)
    (cut9_7_z_up r 4 9 h27)
    (cut9_10_z_up r 4 7)
    (cut7_3_9_10p r h25)
    (cut7_0_9_us r 3 h15)
    (cut7_4_9_us r 0 h7)
    (cut7_9_z_us r 9 4 h19)
    (cut7_10_9_up r 7 h28)
    (cut10_3_z_up r 7 10)
    (cut10_0_z_up r 7 3)
    (cut10_4_z_up r 7 0)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed30066 (r : Model) : Yes (asgn r) (seeds 30066) :=
  moveClause r 30066 (sparseMask 0xcd011701aa01c004d804ea052b05da05ec07bb084a0856087308ee08f60913094b0968096e09e90b230b71308b30913171317931b73255325732633277327932db32dd32ef37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7427 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6663 r) rfl
  let h16 := neg h (eq6632 r) rfl
  let h17 := neg h (eq6628 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq225 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq750 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq1205 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 4 9 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_9_7_us r 4 h12)
    (cut3_8_7_9s r h6)
    (cut3_7_z_8s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h22)
    (cut0_9_z_us r 3 4 h21)
    (cut0_8_z_9s r 3 h15)
    (cut0_7_z_8s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h23)
    (cut4_9_z_us r 0 4 h20)
    (cut4_8_z_9s r 0 h7)
    (cut4_7_z_8s r 0 h9)
    (cut9_3_z_up r 4 7 h27)
    (cut9_0_z_up r 4 3 h25)
    (cut9_4_z_up r 4 0 h29)
    (cut9_8_z_up r 4 9 h33)
    (cut9_7_z_up r 4 8 h31)
    (cut8_3_9_up r 7 h26)
    (cut8_0_9_up r 3 h24)
    (cut8_4_9_up r 0 h28)
    (cut8_9_z_up r 9 4 h35)
    (cut8_7_9_up r 8 h30)
    (cut7_3_8_us r 7 h10)
    (cut7_0_8_us r 3 h16)
    (cut7_4_8_us r 0 h8)
    (cut7_9_8_up r 4 h34)
    (cut7_8_z_9p r 8 h32)

theorem seed30067 (r : Model) : Yes (asgn r) (seeds 30067) :=
  moveClause r 30067 (sparseMask 0xc9011701c004ea052b05ec06ff0913094b098109e90b230b71307f30853147314f31f532413243324d32a332a532f132f732f93403341136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq6694 r) rfl
  let h18 := neg h (eq6611 r) rfl
  let h19 := neg h (eq6607 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq663 r) rfl
  let h25 := neg h (eq141 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 3 0 4 9 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_4_6_us r 0 h16)
    (cut3_9_6_us r 4 h14)
    (cut3_10_6_9s r h6)
    (cut3_6_z_10s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_4_z_us r 3 0 h24)
    (cut0_9_z_us r 3 4 h23)
    (cut0_10_z_9s r 3 h17)
    (cut0_6_z_10s r 3 h19)
    (cut4_3_z_6s r 0 h15)
    (cut4_0_z_us r 0 3 h25)
    (cut4_9_z_us r 0 4 h22)
    (cut4_10_z_9s r 0 h11)
    (cut4_6_z_10s r 0 h10)
    (cut9_3_z_up r 4 6 h27)
    (cut9_0_z_up r 4 3 h26)
    (cut9_4_z_up r 4 0 h28)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut10_3_z_up r 9 6)
    (cut10_0_z_up r 9 3)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut6_3_10_us r 6 h12)
    (cut6_0_10_us r 3 h18)
    (cut6_4_10_us r 0 h9)
    (cut6_9_10_us r 4 h7)
    (cut6_10_z_9s r 10 h8)

theorem seed30068 (r : Model) : Yes (asgn r) (seeds 30068) :=
  moveClause r 30068 (sparseMask 0xcd011701c004ea052b05ec07c70913094b0966098109ca09e90b230b71308b30913185318d31f532553257326332a732a932f132fb32fd37b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq997 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6694 r) rfl
  let h16 := neg h (eq6642 r) rfl
  let h17 := neg h (eq6638 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := neg h (eq1163 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1254 r) rfl
  sixTest r.q 3 0 4 9 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_9_7_us r 4 h12)
    (cut3_10_7_9s r h6)
    (cut3_7_z_10s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h22)
    (cut0_9_z_us r 3 4 h21)
    (cut0_10_z_9s r 3 h15)
    (cut0_7_z_10s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h23)
    (cut4_9_z_us r 0 4 h20)
    (cut4_10_z_9s r 0 h9)
    (cut4_7_z_10s r 0 h8)
    (cut9_3_z_up r 4 7 h25)
    (cut9_0_z_up r 4 3 h24)
    (cut9_4_z_up r 4 0 h26)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut10_3_z_up r 9 7)
    (cut10_0_z_up r 9 3)
    (cut10_4_z_up r 9 0)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut7_3_10_us r 7 h10)
    (cut7_0_10_us r 3 h16)
    (cut7_4_10_us r 0 h7)
    (cut7_9_10_up r 4 h27)
    (cut7_10_z_9p r 10 h28)

theorem seed30069 (r : Model) : Yes (asgn r) (seeds 30069) :=
  moveClause r 30069 (sparseMask 0xc50117052b060f07c7098509b509cd09e90b230b753073307930e930f13185318d322f3231323b3259325b32a932c532c732fb32fd335f3391339335c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq777 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6799 r) rfl
  let h13 := neg h (eq6798 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6745 r) rfl
  let h16 := neg h (eq6744 r) rfl
  let h17 := neg h (eq6729 r) rfl
  let h18 := neg h (eq6724 r) rfl
  let h19 := neg h (eq6723 r) rfl
  let h20 := neg h (eq6642 r) rfl
  let h21 := neg h (eq6638 r) rfl
  let h22 := neg h (eq6564 r) rfl
  let h23 := neg h (eq6560 r) rfl
  let h24 := neg h (eq6504 r) rfl
  let h25 := neg h (eq6501 r) rfl
  let h26 := neg h (eq1256 r) rfl
  let h27 := neg h (eq1244 r) rfl
  let h28 := neg h (eq1220 r) rfl
  let h29 := neg h (eq663 r) rfl
  let h30 := neg h (eq141 r) rfl
  sixTest r.q 3 0 4 10 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_5_us r 3 h24)
    (cut3_4_5_us r 0 h19)
    (cut3_10_5_us r 4 h17)
    (cut3_7_5_10s r h6)
    (cut3_5_z_7s r 5 h16)
    (cut0_3_z_5s r 3 h25)
    (cut0_4_z_us r 3 0 h29)
    (cut0_10_z_us r 3 4 h28)
    (cut0_7_z_10s r 3 h21)
    (cut0_5_z_7s r 3 h23)
    (cut4_3_z_5s r 0 h18)
    (cut4_0_z_us r 0 3 h30)
    (cut4_10_z_us r 0 4 h27)
    (cut4_7_z_10s r 0 h11)
    (cut4_5_z_7s r 0 h13)
    (cut10_3_z_up r 4 5)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut7_3_10_us r 5 h14)
    (cut7_0_10_us r 3 h20)
    (cut7_4_10_us r 0 h10)
    (cut7_10_z_us r 10 4 h26)
    (cut7_5_10_us r 7 h7)
    (cut5_3_7_us r 5 h15)
    (cut5_0_7_us r 3 h22)
    (cut5_4_7_us r 0 h12)
    (cut5_10_7_us r 4 h9)
    (cut5_7_z_10s r 7 h8)

theorem seed30070 (r : Model) : Yes (asgn r) (seeds 30070) :=
  moveClause r 30070 (sparseMask 0xcd011701a604d6052b05d807bb0848087908ec098509b509cc09d009e90b230b75308b30913171317931bf3255325732653277327932db32dd32ff37bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7435 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6667 r) rfl
  let h16 := neg h (eq6632 r) rfl
  let h17 := neg h (eq6628 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq212 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq749 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 4 10 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_10_7_us r 4 h12)
    (cut3_8_7_10s r h6)
    (cut3_7_z_8s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h22)
    (cut0_10_z_us r 3 4 h21)
    (cut0_8_z_10s r 3 h15)
    (cut0_7_z_8s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h23)
    (cut4_10_z_us r 0 4 h20)
    (cut4_8_z_10s r 0 h7)
    (cut4_7_z_8s r 0 h9)
    (cut10_3_z_up r 4 7)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut8_3_10_up r 7 h25)
    (cut8_0_10_up r 3 h24)
    (cut8_4_10_up r 0 h26)
    (cut8_10_z_up r 10 4 h30)
    (cut8_7_10_up r 8 h27)
    (cut7_3_8_us r 7 h10)
    (cut7_0_8_us r 3 h16)
    (cut7_4_8_us r 0 h8)
    (cut7_10_8_up r 4 h29)
    (cut7_8_z_10p r 8 h28)

theorem seed30071 (r : Model) : Yes (asgn r) (seeds 30071) :=
  moveClause r 30071 (sparseMask 0xcd0117052b07c1090f0966098509b509ca09e90b230b75308b3091317b318331f3325532573265328f329132eb32ed330137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq994 r) rfl
  let h6 := neg h (eq7436 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6743 r) rfl
  let h14 := neg h (eq6742 r) rfl
  let h15 := neg h (eq6693 r) rfl
  let h16 := neg h (eq6637 r) rfl
  let h17 := neg h (eq6633 r) rfl
  let h18 := neg h (eq6516 r) rfl
  let h19 := neg h (eq6513 r) rfl
  let h20 := neg h (eq1244 r) rfl
  let h21 := neg h (eq1220 r) rfl
  let h22 := neg h (eq663 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := pos h (eq1204 r) rfl
  let h25 := pos h (eq1254 r) rfl
  sixTest r.q 3 0 4 10 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_7_us r 3 h18)
    (cut3_4_7_us r 0 h14)
    (cut3_10_7_us r 4 h12)
    (cut3_9_7_10s r h6)
    (cut3_7_z_9s r 7 h11)
    (cut0_3_z_7s r 3 h19)
    (cut0_4_z_us r 3 0 h22)
    (cut0_10_z_us r 3 4 h21)
    (cut0_9_z_10s r 3 h15)
    (cut0_7_z_9s r 3 h17)
    (cut4_3_z_7s r 0 h13)
    (cut4_0_z_us r 0 3 h23)
    (cut4_10_z_us r 0 4 h20)
    (cut4_9_z_10s r 0 h7)
    (cut4_7_z_9s r 0 h9)
    (cut10_3_z_up r 4 7)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_3_10_up r 7)
    (cut9_0_10_up r 3)
    (cut9_4_10_up r 0)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_3_9_us r 7 h10)
    (cut7_0_9_us r 3 h16)
    (cut7_4_9_us r 0 h8)
    (cut7_10_9_up r 4 h25)
    (cut7_9_z_10p r 9 h24)

theorem seed30072 (r : Model) : Yes (asgn r) (seeds 30072) :=
  moveClause r 30072 (sparseMask 0xd1018f01a601eb02af02c004d607cb07df0848087908ec098509cd09d009e90a4d0c0b3087308d3097309d318931bf32773279327d32ab371337153753) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq1086 r) rfl
  let h6 := neg h (eq7381 r) rfl
  let h7 := neg h (eq7350 r) rfl
  let h8 := neg h (eq7349 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6667 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6522 r) rfl
  let h16 := neg h (eq6519 r) rfl
  let h17 := neg h (eq6514 r) rfl
  let h18 := neg h (eq6511 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1220 r) rfl
  let h21 := neg h (eq1009 r) rfl
  let h22 := neg h (eq999 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq201 r) rfl
  let h25 := pos h (eq212 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1143 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 7 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_8_us r 3 h15)
    (cut3_7_8_us r 0 h12)
    (cut3_1_8_7s r h7)
    (cut3_10_8_us r 1 h10)
    (cut3_8_z_10s r 8 h9)
    (cut0_3_z_8s r 3 h16)
    (cut0_7_z_us r 3 0 h22)
    (cut0_1_z_7s r 3 h18)
    (cut0_10_z_us r 3 1 h20)
    (cut0_8_z_10s r 3 h13)
    (cut7_3_z_8s r 0 h11)
    (cut7_0_z_us r 0 3 h24)
    (cut7_1_z_us r 0 7 h23)
    (cut7_10_z_us r 0 1 h19)
    (cut7_8_z_10p r 0 h29)
    (cut1_3_7_8s r h8)
    (cut1_0_7_us r 3 h17)
    (cut1_7_z_us r 7 0 h21)
    (cut1_10_7_us r 1 h14)
    (cut1_8_7_10s r h6)
    (cut10_3_z_up r 1 8)
    (cut10_0_z_up r 1 3)
    (cut10_7_z_up r 1 0)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut8_3_10_up r 8 h27)
    (cut8_0_10_up r 3 h25)
    (cut8_7_10_up r 0 h28)
    (cut8_1_10_up r 7 h26)
    (cut8_10_z_up r 10 1 h30)

theorem seed30073 (r : Model) : Yes (asgn r) (seeds 30073) :=
  moveClause r 30073 (sparseMask 0xc501ab01c004d904ea051b05db05ec061b06c006d0087d08c508f609130957096e09e90b710c4d3073307930c330c530fd3105323732393287328932df338335ab35ad38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq783 r) rfl
  let h6 := neg h (eq7528 r) rfl
  let h7 := neg h (eq7527 r) rfl
  let h8 := neg h (eq7170 r) rfl
  let h9 := neg h (eq7169 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq6574 r) rfl
  let h17 := neg h (eq6570 r) rfl
  let h18 := neg h (eq6542 r) rfl
  let h19 := neg h (eq6541 r) rfl
  let h20 := neg h (eq6504 r) rfl
  let h21 := neg h (eq6501 r) rfl
  let h22 := neg h (eq1197 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq1124 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq751 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq865 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 8 4 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_5_us r 3 h20)
    (cut3_8_5_us r 0 h15)
    (cut3_4_5_8s r h9)
    (cut3_9_5_us r 4 h14)
    (cut3_5_z_9s r 5 h13)
    (cut0_3_z_5s r 3 h21)
    (cut0_8_z_us r 3 0 h25)
    (cut0_4_z_8s r 3 h19)
    (cut0_9_z_us r 3 4 h23)
    (cut0_5_z_9s r 3 h17)
    (cut8_3_z_us r 0 5 h27)
    (cut8_0_z_us r 0 3 h28)
    (cut8_4_z_us r 0 8 h26)
    (cut8_9_z_up r 0 4 h35)
    (cut8_5_z_9p r 0 h32)
    (cut4_3_8_5s r h8)
    (cut4_0_8_us r 3 h18)
    (cut4_8_z_us r 8 0 h24)
    (cut4_9_8_us r 4 h11)
    (cut4_5_8_9s r h7)
    (cut9_3_z_up r 4 5 h30)
    (cut9_0_z_up r 4 3 h29)
    (cut9_8_z_up r 4 0 h34)
    (cut9_4_z_up r 4 8 h31)
    (cut9_5_z_up r 4 9 h33)
    (cut5_3_9_us r 5 h12)
    (cut5_0_9_us r 3 h16)
    (cut5_8_9_us r 0 h10)
    (cut5_4_9_8s r h6)
    (cut5_9_z_us r 9 4 h22)

theorem seed30074 (r : Model) : Yes (asgn r) (seeds 30074) :=
  moveClause r 30074 (sparseMask 0xc901ab01c004d904ea052105da05ec06f30791079e087d08e308f60913094b096e09e90b6b0c8d307f308530c730c93133313b324b324d3273327532ef33f136b336b5387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7530 r) rfl
  let h7 := neg h (eq7529 r) rfl
  let h8 := neg h (eq7302 r) rfl
  let h9 := neg h (eq7301 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6544 r) rfl
  let h19 := neg h (eq6543 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1191 r) rfl
  let h23 := neg h (eq1163 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq225 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq1208 r) rfl
  sixTest r.q 3 0 9 4 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_9_6_us r 0 h14)
    (cut3_4_6_9s r h9)
    (cut3_8_6_us r 4 h15)
    (cut3_6_z_8s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_9_z_us r 3 0 h23)
    (cut0_4_z_9s r 3 h19)
    (cut0_8_z_us r 3 4 h25)
    (cut0_6_z_8s r 3 h17)
    (cut9_3_z_up r 0 6 h30)
    (cut9_0_z_up r 0 3 h29)
    (cut9_4_z_up r 0 9 h32)
    (cut9_8_z_up r 0 4 h34)
    (cut9_6_z_up r 0 8 h33)
    (cut4_3_9_6s r h8)
    (cut4_0_9_us r 3 h18)
    (cut4_9_z_us r 9 0 h22)
    (cut4_8_9_us r 4 h11)
    (cut4_6_9_8s r h7)
    (cut8_3_z_us r 4 6 h27)
    (cut8_0_z_us r 4 3 h28)
    (cut8_9_z_up r 4 0 h35)
    (cut8_4_z_9p r 4 h31)
    (cut8_6_z_us r 4 8 h26)
    (cut6_3_8_us r 6 h12)
    (cut6_0_8_us r 3 h16)
    (cut6_9_8_us r 0 h10)
    (cut6_4_8_9s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed30075 (r : Model) : Yes (asgn r) (seeds 30075) :=
  moveClause r 30075 (sparseMask 0xc901c004ea052105ec06ff0913094b098509c709e90b750c8d307f308530c730c93147314f324d324f32a332a532f1341136b336b538df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq897 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7302 r) rfl
  let h9 := neg h (eq7301 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6611 r) rfl
  let h17 := neg h (eq6607 r) rfl
  let h18 := neg h (eq6544 r) rfl
  let h19 := neg h (eq6543 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1253 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq1191 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq759 r) rfl
  sixTest r.q 3 0 9 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_9_6_us r 0 h15)
    (cut3_4_6_9s r h9)
    (cut3_10_6_us r 4 h14)
    (cut3_6_z_10s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_9_z_us r 3 0 h25)
    (cut0_4_z_9s r 3 h19)
    (cut0_10_z_us r 3 4 h23)
    (cut0_6_z_10s r 3 h17)
    (cut9_3_z_up r 0 6 h27)
    (cut9_0_z_up r 0 3 h26)
    (cut9_4_z_up r 0 9 h28)
    (cut9_10_z_up r 0 4)
    (cut9_6_z_10p r 0)
    (cut4_3_9_6s r h8)
    (cut4_0_9_us r 3 h18)
    (cut4_9_z_us r 9 0 h24)
    (cut4_10_9_us r 4 h11)
    (cut4_6_9_10s r h7)
    (cut10_3_z_up r 4 6)
    (cut10_0_z_up r 4 3)
    (cut10_9_z_up r 4 0)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h12)
    (cut6_0_10_us r 3 h16)
    (cut6_9_10_us r 0 h10)
    (cut6_4_10_9s r h6)
    (cut6_10_z_us r 10 4 h22)

theorem seed30076 (r : Model) : Yes (asgn r) (seeds 30076) :=
  moveClause r 30076 (sparseMask 0xc901ab04d9052705d806f30791087d08e3098509b509d009e90b6b0ccb307f308530cb30cd3133313b324b324f3273327532ff33f536c136c338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq891 r) rfl
  let h6 := neg h (eq7536 r) rfl
  let h7 := neg h (eq7535 r) rfl
  let h8 := neg h (eq7309 r) rfl
  let h9 := neg h (eq7308 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq6601 r) rfl
  let h17 := neg h (eq6597 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1088 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq622 r) rfl
  let h28 := neg h (eq215 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq1257 r) rfl
  sixTest r.q 3 0 10 4 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_10_6_us r 0 h14)
    (cut3_4_6_10s r h9)
    (cut3_8_6_us r 4 h15)
    (cut3_6_z_8s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_10_z_us r 3 0 h23)
    (cut0_4_z_10s r 3 h19)
    (cut0_8_z_us r 3 4 h25)
    (cut0_6_z_8s r 3 h17)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_6_z_up r 0 8)
    (cut4_3_10_6s r h8)
    (cut4_0_10_us r 3 h18)
    (cut4_10_z_us r 10 0 h22)
    (cut4_8_10_us r 4 h11)
    (cut4_6_10_8s r h7)
    (cut8_3_z_us r 4 6 h27)
    (cut8_0_z_us r 4 3 h28)
    (cut8_10_z_up r 4 0 h30)
    (cut8_4_z_10p r 4 h29)
    (cut8_6_z_us r 4 8 h26)
    (cut6_3_8_us r 6 h12)
    (cut6_0_8_us r 3 h16)
    (cut6_10_8_us r 0 h10)
    (cut6_4_8_10s r h6)
    (cut6_8_z_us r 8 4 h24)

theorem seed30077 (r : Model) : Yes (asgn r) (seeds 30077) :=
  moveClause r 30077 (sparseMask 0xc901c004ea052706f9079e09130961098509b509e90b710ccb307f308530cb30cd313d3145324d324f328b328d3301340336c136c338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq894 r) rfl
  let h6 := neg h (eq7580 r) rfl
  let h7 := neg h (eq7579 r) rfl
  let h8 := neg h (eq7309 r) rfl
  let h9 := neg h (eq7308 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq6606 r) rfl
  let h17 := neg h (eq6602 r) rfl
  let h18 := neg h (eq6546 r) rfl
  let h19 := neg h (eq6545 r) rfl
  let h20 := neg h (eq6510 r) rfl
  let h21 := neg h (eq6507 r) rfl
  let h22 := neg h (eq1244 r) rfl
  let h23 := neg h (eq1220 r) rfl
  let h24 := neg h (eq1202 r) rfl
  let h25 := neg h (eq1163 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  sixTest r.q 3 0 10 4 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_0_6_us r 3 h20)
    (cut3_10_6_us r 0 h14)
    (cut3_4_6_10s r h9)
    (cut3_9_6_us r 4 h15)
    (cut3_6_z_9s r 6 h13)
    (cut0_3_z_6s r 3 h21)
    (cut0_10_z_us r 3 0 h23)
    (cut0_4_z_10s r 3 h19)
    (cut0_9_z_us r 3 4 h25)
    (cut0_6_z_9s r 3 h17)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)
    (cut10_4_z_up r 0 10)
    (cut10_9_z_up r 0 4)
    (cut10_6_z_up r 0 9)
    (cut4_3_10_6s r h8)
    (cut4_0_10_us r 3 h18)
    (cut4_10_z_us r 10 0 h22)
    (cut4_9_10_us r 4 h11)
    (cut4_6_10_9s r h7)
    (cut9_3_z_up r 4 6 h27)
    (cut9_0_z_up r 4 3 h26)
    (cut9_10_z_up r 4 0)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h28)
    (cut6_3_9_us r 6 h12)
    (cut6_0_9_us r 3 h16)
    (cut6_10_9_us r 0 h10)
    (cut6_4_9_10s r h6)
    (cut6_9_z_us r 9 4 h24)

theorem seed30078 (r : Model) : Yes (asgn r) (seeds 30078) :=
  moveClause r 30078 (sparseMask 0x6900c90145018f0201028102af04c50625063d06af06ed078107b1082d083d0a4f0ac30b81307f308530eb30ed31113115312931313169316d32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq888 r) rfl
  let h6 := neg h (eq7159 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq6562 r) rfl
  let h20 := neg h (eq6561 r) rfl
  let h21 := neg h (eq6510 r) rfl
  let h22 := neg h (eq6507 r) rfl
  let h23 := neg h (eq1056 r) rfl
  let h24 := neg h (eq1048 r) rfl
  let h25 := neg h (eq962 r) rfl
  let h26 := neg h (eq857 r) rfl
  let h27 := neg h (eq800 r) rfl
  let h28 := neg h (eq788 r) rfl
  let h29 := neg h (eq612 r) rfl
  let h30 := neg h (eq345 r) rfl
  let h31 := neg h (eq322 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq201 r) rfl
  let h34 := neg h (eq164 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 1 0 5 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_6_us r 3 h17)
    (cut3_0_6_us r 1 h21)
    (cut3_5_6_us r 0 h12)
    (cut3_7_6_5s r h6)
    (cut3_6_z_7s r 6 h10)
    (cut1_3_z_6s r 3 h18)
    (cut1_0_z_us r 3 1 h35)
    (cut1_5_z_us r 3 0 h27)
    (cut1_7_z_5s r 3 h19)
    (cut1_6_z_7s r 3 h14)
    (cut0_3_z_6s r 1 h22)
    (cut0_1_z_us r 1 3 h32)
    (cut0_5_z_us r 1 0 h28)
    (cut0_7_z_5s r 1 h20)
    (cut0_6_z_7s r 1 h16)
    (cut5_3_z_6s r 0 h11)
    (cut5_1_z_us r 0 3 h31)
    (cut5_0_z_us r 0 1 h34)
    (cut5_7_z_us r 0 5 h24)
    (cut5_6_z_7s r 0 h8)
    (cut7_3_z_us r 5 6 h29)
    (cut7_1_z_us r 5 3 h30)
    (cut7_0_z_us r 5 1 h33)
    (cut7_5_z_us r 5 0 h26)
    (cut7_6_z_us r 5 7 h25)
    (cut6_3_7_us r 6 h9)
    (cut6_1_7_us r 3 h13)
    (cut6_0_7_us r 1 h15)
    (cut6_5_7_us r 0 h7)
    (cut6_7_z_us r 7 5 h23)

theorem seed30079 (r : Model) : Yes (asgn r) (seeds 30079) :=
  moveClause r 30079 (sparseMask 0x6900cd016d01ab0201029902c304d907030719079107bb084b086908e308ef0a4f0ac30bc7308b309131353137315131553171317931af31b3325d325f3277327933eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq991 r) rfl
  let h6 := neg h (eq7291 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6628 r) rfl
  let h17 := neg h (eq6614 r) rfl
  let h18 := neg h (eq6612 r) rfl
  let h19 := neg h (eq6599 r) rfl
  let h20 := neg h (eq6598 r) rfl
  let h21 := neg h (eq6516 r) rfl
  let h22 := neg h (eq6513 r) rfl
  let h23 := neg h (eq1145 r) rfl
  let h24 := neg h (eq1139 r) rfl
  let h25 := neg h (eq1063 r) rfl
  let h26 := neg h (eq970 r) rfl
  let h27 := neg h (eq910 r) rfl
  let h28 := neg h (eq899 r) rfl
  let h29 := neg h (eq622 r) rfl
  let h30 := neg h (eq355 r) rfl
  let h31 := neg h (eq334 r) rfl
  let h32 := neg h (eq258 r) rfl
  let h33 := neg h (eq215 r) rfl
  let h34 := neg h (eq184 r) rfl
  let h35 := neg h (eq54 r) rfl
  sixTest r.q 3 1 0 6 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩ ⟨(swap r _ _ h5.2),h5.1⟩
    (cut3_1_7_us r 3 h17)
    (cut3_0_7_us r 1 h21)
    (cut3_6_7_us r 0 h12)
    (cut3_8_7_6s r h6)
    (cut3_7_z_8s r 7 h10)
    (cut1_3_z_7s r 3 h18)
    (cut1_0_z_us r 3 1 h35)
    (cut1_6_z_us r 3 0 h27)
    (cut1_8_z_6s r 3 h19)
    (cut1_7_z_8s r 3 h14)
    (cut0_3_z_7s r 1 h22)
    (cut0_1_z_us r 1 3 h32)
    (cut0_6_z_us r 1 0 h28)
    (cut0_8_z_6s r 1 h20)
    (cut0_7_z_8s r 1 h16)
    (cut6_3_z_7s r 0 h11)
    (cut6_1_z_us r 0 3 h31)
    (cut6_0_z_us r 0 1 h34)
    (cut6_8_z_us r 0 6 h24)
    (cut6_7_z_8s r 0 h8)
    (cut8_3_z_us r 6 7 h29)
    (cut8_1_z_us r 6 3 h30)
    (cut8_0_z_us r 6 1 h33)
    (cut8_6_z_us r 6 0 h26)
    (cut8_7_z_us r 6 8 h25)
    (cut7_3_8_us r 7 h9)
    (cut7_1_8_us r 3 h13)
    (cut7_0_8_us r 1 h15)
    (cut7_6_8_us r 0 h7)
    (cut7_8_z_us r 8 6 h23)

end ElevenFiveSAT
