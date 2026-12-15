import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23840 (r : Model) : Yes (asgn r) (seeds 23840) :=
  moveClause r 23840 (sparseMask 0x3d016d0401049704af059905b1066d0685069b0703075b076f0adf0b590b8130bb30bd30df30e7322f3231323333173319) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6840 r) rfl
  let h6 := neg h (eq6839 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6538 r) rfl
  let h13 := neg h (eq6537 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 3 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h11)
    (cut0_3_6_5s r h6)
    (cut0_4_6_us r 3 h13)
    (cut0_6_z_us r 6 4 h16)
    (cut5_0_z_6s r 0 h10)
    (cut5_3_z_us r 0 5 h23)
    (cut5_4_z_us r 0 3 h21)
    (cut5_6_z_us r 0 4 h14)
    (cut3_0_5_6s r h5)
    (cut3_5_z_us r 5 0 h19)
    (cut3_4_5_us r 3 h9)
    (cut3_6_5_us r 4 h7)
    (cut4_0_z_6s r 3 h12)
    (cut4_5_z_us r 3 0 h18)
    (cut4_3_z_5s r 3 h8)
    (cut4_6_z_us r 3 4 h15)
    (cut6_0_z_us r 4 6 h24)
    (cut6_5_z_us r 4 0 h17)
    (cut6_3_z_us r 4 5 h22)
    (cut6_4_z_us r 4 3 h20)

theorem seed23841 (r : Model) : Yes (asgn r) (seeds 23841) :=
  moveClause r 23841 (sparseMask 0x47018f0401049704c5059905c7066d068506af07cb081b082d0adf0b630b8130bf30c130e930f1322f32313235331b331d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6842 r) rfl
  let h6 := neg h (eq6841 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h11)
    (cut0_3_7_5s r h6)
    (cut0_4_7_us r 3 h13)
    (cut0_7_z_us r 7 4 h16)
    (cut5_0_z_7s r 0 h10)
    (cut5_3_z_us r 0 5 h23)
    (cut5_4_z_us r 0 3 h21)
    (cut5_7_z_us r 0 4 h14)
    (cut3_0_5_7s r h5)
    (cut3_5_z_us r 5 0 h19)
    (cut3_4_5_us r 3 h9)
    (cut3_7_5_us r 4 h7)
    (cut4_0_z_7s r 3 h12)
    (cut4_5_z_us r 3 0 h18)
    (cut4_3_z_5s r 3 h8)
    (cut4_7_z_us r 3 4 h15)
    (cut7_0_z_us r 4 7 h24)
    (cut7_5_z_us r 4 0 h17)
    (cut7_3_z_us r 4 5 h22)
    (cut7_4_z_us r 4 3 h20)

theorem seed23842 (r : Model) : Yes (asgn r) (seeds 23842) :=
  moveClause r 23842 (sparseMask 0x2500c504970599066d0685098509b509bf0adf0b750b8130cb30cd3107310f322f3231323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 0 5 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h11)
    (cut0_3_10_5s r h6)
    (cut0_4_10_us r 3 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut5_0_z_10s r 0 h10)
    (cut5_3_z_us r 0 5 h20)
    (cut5_4_z_us r 0 3 h19)
    (cut5_10_z_us r 0 4 h14)
    (cut3_0_5_10s r h5)
    (cut3_5_z_us r 5 0 h18)
    (cut3_4_5_us r 3 h9)
    (cut3_10_5_us r 4 h7)
    (cut4_0_z_10s r 3 h12)
    (cut4_5_z_us r 3 0 h17)
    (cut4_3_z_5s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_5_z_up r 4 0)
    (cut10_3_z_up r 4 5)
    (cut10_4_z_up r 4 3)

theorem seed23845 (r : Model) : Yes (asgn r) (seeds 23845) :=
  moveClause r 23845 (sparseMask 0x145016d0401049704af050f05b10625066d069b0703075b076f09fd0af90b813073307930bb30bd323332b932bb35933595) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7158 r) rfl
  let h6 := neg h (eq7157 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h19)
    (cut0_3_z_5s r 4 h13)
    (cut0_6_z_us r 4 3 h16)
    (cut0_4_z_6s r 4 h11)
    (cut5_0_z_us r 0 4 h24)
    (cut5_3_z_us r 0 5 h22)
    (cut5_6_z_us r 0 3 h14)
    (cut5_4_z_6s r 0 h7)
    (cut3_0_5_us r 4 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut3_6_5_us r 3 h9)
    (cut3_4_5_6s r h6)
    (cut6_0_z_us r 3 4 h23)
    (cut6_5_z_us r 3 0 h17)
    (cut6_3_z_us r 3 5 h21)
    (cut6_4_z_us r 3 6 h20)
    (cut4_0_6_us r 4 h10)
    (cut4_5_6_us r 0 h8)
    (cut4_3_6_5s r h5)
    (cut4_6_z_us r 6 3 h15)

theorem seed23849 (r : Model) : Yes (asgn r) (seeds 23849) :=
  moveClause r 23849 (sparseMask 0x1f00c501c0049704af04ea066d069b06d0076f079e090109610af90b8130fd3105313d313f31453233332333253349359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6846 r) rfl
  let h8 := neg h (eq6845 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 5 3 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h14)
    (cut0_3_9_5s r h8)
    (cut0_6_9_us r 3 h12)
    (cut0_9_z_6s r 9 h11)
    (cut5_0_z_9s r 0 h13)
    (cut5_3_z_us r 0 5 h20)
    (cut5_6_z_us r 0 3 h16)
    (cut5_9_z_6s r 0 h6)
    (cut3_0_5_9s r h7)
    (cut3_5_z_us r 5 0 h18)
    (cut3_6_5_us r 3 h9)
    (cut3_9_5_6s r h5)
    (cut6_0_z_9s r 3 h10)
    (cut6_5_z_us r 3 0 h17)
    (cut6_3_z_us r 3 5 h19)
    (cut6_9_z_us r 3 6 h15)
    (cut9_0_z_up r 6 9 h21)
    (cut9_5_z_up r 6 0 h23)
    (cut9_3_z_up r 6 5 h22)
    (cut9_6_z_up r 6 3 h24)

theorem seed23851 (r : Model) : Yes (asgn r) (seeds 23851) :=
  moveClause r 23851 (sparseMask 0x2500c5049704af066d069b076f097509c70af90b813107310f31473149314f323333273329334d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6848 r) rfl
  let h8 := neg h (eq6847 r) rfl
  let h9 := neg h (eq6725 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 0 5 3 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h14)
    (cut0_3_10_5s r h8)
    (cut0_6_10_us r 3 h12)
    (cut0_10_z_6s r 10 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_3_z_us r 0 5 h20)
    (cut5_6_z_us r 0 3 h16)
    (cut5_10_z_6s r 0 h6)
    (cut3_0_5_10s r h7)
    (cut3_5_z_us r 5 0 h18)
    (cut3_6_5_us r 3 h9)
    (cut3_10_5_6s r h5)
    (cut6_0_z_10s r 3 h10)
    (cut6_5_z_us r 3 0 h17)
    (cut6_3_z_us r 3 5 h19)
    (cut6_10_z_us r 3 6 h15)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_3_z_up r 6 5)
    (cut10_6_z_up r 6 3)

theorem seed23858 (r : Model) : Yes (asgn r) (seeds 23858) :=
  moveClause r 23858 (sparseMask 0x2500c5049704c5066d06af082d097909cd0b030b813107310f31853187318d323533273329335f35a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6848 r) rfl
  let h8 := neg h (eq6847 r) rfl
  let h9 := neg h (eq6726 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 0 5 3 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h14)
    (cut0_3_10_5s r h8)
    (cut0_7_10_us r 3 h12)
    (cut0_10_z_7s r 10 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_3_z_us r 0 5 h20)
    (cut5_7_z_us r 0 3 h16)
    (cut5_10_z_7s r 0 h6)
    (cut3_0_5_10s r h7)
    (cut3_5_z_us r 5 0 h18)
    (cut3_7_5_us r 3 h9)
    (cut3_10_5_7s r h5)
    (cut7_0_z_10s r 3 h10)
    (cut7_5_z_us r 3 0 h17)
    (cut7_3_z_us r 3 5 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)

theorem seed23861 (r : Model) : Yes (asgn r) (seeds 23861) :=
  moveClause r 23861 (sparseMask 0x14501ab0401049704d9051b05db0625066d06c1087d08c508d509fd0b0b0b813073307930c330c5323732d332d535ab35ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7170 r) rfl
  let h6 := neg h (eq7169 r) rfl
  let h7 := neg h (eq6806 r) rfl
  let h8 := neg h (eq6805 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h19)
    (cut0_3_z_5s r 4 h13)
    (cut0_8_z_us r 4 3 h16)
    (cut0_4_z_8s r 4 h11)
    (cut5_0_z_us r 0 4 h24)
    (cut5_3_z_us r 0 5 h22)
    (cut5_8_z_us r 0 3 h14)
    (cut5_4_z_8s r 0 h7)
    (cut3_0_5_us r 4 h12)
    (cut3_5_z_us r 5 0 h18)
    (cut3_8_5_us r 3 h9)
    (cut3_4_5_8s r h6)
    (cut8_0_z_us r 3 4 h23)
    (cut8_5_z_us r 3 0 h17)
    (cut8_3_z_us r 3 5 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut4_0_8_us r 4 h10)
    (cut4_5_8_us r 0 h8)
    (cut4_3_8_5s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed23865 (r : Model) : Yes (asgn r) (seeds 23865) :=
  moveClause r 23865 (sparseMask 0x1f00c501aa01c0049704d904ea066d06c106d008d508f60909096e0b0b0b8130fd310531b731b9323733233325336f35b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6846 r) rfl
  let h8 := neg h (eq6845 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 5 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h13)
    (cut0_3_9_5s r h8)
    (cut0_8_9_us r 3 h11)
    (cut0_9_z_8s r 9 h10)
    (cut5_0_z_9s r 0 h12)
    (cut5_3_z_us r 0 5 h18)
    (cut5_8_z_us r 0 3 h14)
    (cut5_9_z_8s r 0 h6)
    (cut3_0_5_9s r h7)
    (cut3_5_z_us r 5 0 h16)
    (cut3_8_5_us r 3 h9)
    (cut3_9_5_8s r h5)
    (cut8_0_z_9p r 3 h19)
    (cut8_5_z_us r 3 0 h15)
    (cut8_3_z_us r 3 5 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_5_z_up r 8 0 h22)
    (cut9_3_z_up r 8 5 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed23867 (r : Model) : Yes (asgn r) (seeds 23867) :=
  moveClause r 23867 (sparseMask 0x2500c501a6049704d9066d06c108d5097d09d00b0b0b813107310f31bf31c1323733273329337335b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6848 r) rfl
  let h8 := neg h (eq6847 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 5 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_3_10_5s r h8)
    (cut0_8_10_us r 3 h11)
    (cut0_10_z_8s r 10 h10)
    (cut5_0_z_10s r 0 h12)
    (cut5_3_z_us r 0 5 h18)
    (cut5_8_z_us r 0 3 h14)
    (cut5_10_z_8s r 0 h6)
    (cut3_0_5_10s r h7)
    (cut3_5_z_us r 5 0 h16)
    (cut3_8_5_us r 3 h9)
    (cut3_10_5_8s r h5)
    (cut8_0_z_10p r 3 h19)
    (cut8_5_z_us r 3 0 h15)
    (cut8_3_z_us r 3 5 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)

theorem seed23871 (r : Model) : Yes (asgn r) (seeds 23871) :=
  moveClause r 23871 (sparseMask 0x3d01c00401049704ea066d06d006f9079e095709610b110b8130df30e7313d313f31453239328d331733193377337935bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7177 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6840 r) rfl
  let h9 := neg h (eq6839 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6728 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 5 3 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_3_6_5s r h9)
    (cut0_9_6_us r 3 h13)
    (cut0_6_z_9s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_3_z_us r 0 5 h20)
    (cut5_9_z_us r 0 3 h18)
    (cut5_6_z_9s r 0 h7)
    (cut3_0_5_6s r h8)
    (cut3_5_z_us r 5 0 h19)
    (cut3_9_5_us r 3 h11)
    (cut3_6_5_9s r h5)
    (cut9_0_z_up r 3 6 h21)
    (cut9_5_z_up r 3 0 h23)
    (cut9_3_z_up r 3 5 h22)
    (cut9_6_z_up r 3 9 h24)
    (cut6_0_9_us r 6 h12)
    (cut6_5_9_us r 0 h6)
    (cut6_3_9_us r 5 h10)
    (cut6_9_z_us r 9 3 h17)

theorem seed23875 (r : Model) : Yes (asgn r) (seeds 23875) :=
  moveClause r 23875 (sparseMask 0x2500c5049704ea066d06d0095709810b110b813107310f31f331f5323933273329338735c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6848 r) rfl
  let h8 := neg h (eq6847 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_3_10_5s r h8)
    (cut0_9_10_us r 3 h11)
    (cut0_10_z_9s r 10 h10)
    (cut5_0_z_10s r 0 h12)
    (cut5_3_z_us r 0 5 h16)
    (cut5_9_z_us r 0 3 h14)
    (cut5_10_z_9s r 0 h6)
    (cut3_0_5_10s r h7)
    (cut3_5_z_us r 5 0 h15)
    (cut3_9_5_us r 3 h9)
    (cut3_10_5_9s r h5)
    (cut9_0_z_10p r 3)
    (cut9_5_z_up r 3 0 h18)
    (cut9_3_z_up r 3 5 h17)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_5_z_up r 9 0)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)

theorem seed23882 (r : Model) : Yes (asgn r) (seeds 23882) :=
  moveClause r 23882 (sparseMask 0x1900ff01ab028102c3059905db063d068506c1087d088f08d50a410b250b813093309930d730db30f330fb32b333333335) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq6854 r) rfl
  let h6 := neg h (eq6853 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6569 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 5 4 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h9)
    (cut0_4_8_5s r h6)
    (cut0_1_8_us r 4 h13)
    (cut0_8_z_us r 8 1 h16)
    (cut5_0_z_8s r 0 h8)
    (cut5_4_z_us r 0 5 h21)
    (cut5_1_z_us r 0 4 h23)
    (cut5_8_z_us r 0 1 h14)
    (cut4_0_5_8s r h5)
    (cut4_5_z_us r 5 0 h18)
    (cut4_1_5_us r 4 h10)
    (cut4_8_5_us r 1 h7)
    (cut1_0_z_8s r 4 h12)
    (cut1_5_z_us r 4 0 h19)
    (cut1_4_z_5s r 4 h11)
    (cut1_8_z_us r 4 1 h15)
    (cut8_0_z_us r 1 8 h24)
    (cut8_5_z_us r 1 0 h17)
    (cut8_4_z_us r 1 5 h20)
    (cut8_1_z_us r 1 4 h22)

theorem seed23883 (r : Model) : Yes (asgn r) (seeds 23883) :=
  moveClause r 23883 (sparseMask 0x1f00ff01c0028102d4059905ec063d068506d00913092109570a490b250b81309f30a530d730db30fd310532b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 4 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_4_9_5s r h6)
    (cut0_1_9_us r 4 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut5_0_z_9s r 0 h8)
    (cut5_4_z_us r 0 5 h19)
    (cut5_1_z_us r 0 4 h20)
    (cut5_9_z_us r 0 1 h14)
    (cut4_0_5_9s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_1_5_us r 4 h10)
    (cut4_9_5_us r 1 h7)
    (cut1_0_z_9s r 4 h12)
    (cut1_5_z_us r 4 0 h18)
    (cut1_4_z_5s r 4 h11)
    (cut1_9_z_us r 4 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_5_z_up r 1 0 h24)
    (cut9_4_z_up r 1 5 h23)
    (cut9_1_z_up r 1 4 h22)

theorem seed23884 (r : Model) : Yes (asgn r) (seeds 23884) :=
  moveClause r 23884 (sparseMask 0x2500ff02810599063d06850985099109bf0a4d0b250b8130ab30b130d730db3107310f32b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 0 5 4 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h9)
    (cut0_4_10_5s r h6)
    (cut0_1_10_us r 4 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut5_0_z_10s r 0 h8)
    (cut5_4_z_us r 0 5 h19)
    (cut5_1_z_us r 0 4 h20)
    (cut5_10_z_us r 0 1 h14)
    (cut4_0_5_10s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_1_5_us r 4 h10)
    (cut4_10_5_us r 1 h7)
    (cut1_0_z_10s r 4 h12)
    (cut1_5_z_us r 4 0 h18)
    (cut1_4_z_5s r 4 h11)
    (cut1_10_z_us r 4 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_5_z_up r 1 0)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed23885 (r : Model) : Yes (asgn r) (seeds 23885) :=
  moveClause r 23885 (sparseMask 0x1f00ff01c0038f03e2059905ec0655068506d00913092f09570aaf0b330b8130a130a730d930dd30fd310532b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 4 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h9)
    (cut0_4_9_5s r h6)
    (cut0_2_9_us r 4 h13)
    (cut0_9_z_us r 9 2 h16)
    (cut5_0_z_9s r 0 h8)
    (cut5_4_z_us r 0 5 h19)
    (cut5_2_z_us r 0 4 h20)
    (cut5_9_z_us r 0 2 h14)
    (cut4_0_5_9s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_2_5_us r 4 h10)
    (cut4_9_5_us r 2 h7)
    (cut2_0_z_9s r 4 h12)
    (cut2_5_z_us r 4 0 h18)
    (cut2_4_z_5s r 4 h11)
    (cut2_9_z_us r 4 2 h15)
    (cut9_0_z_up r 2 9 h21)
    (cut9_5_z_up r 2 0 h24)
    (cut9_4_z_up r 2 5 h23)
    (cut9_2_z_up r 2 4 h22)

theorem seed23886 (r : Model) : Yes (asgn r) (seeds 23886) :=
  moveClause r 23886 (sparseMask 0x2500ff038f0599065506850985099d09bf0ab30b330b8130ad30b330d930dd3107310f32b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 0 5 4 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h9)
    (cut0_4_10_5s r h6)
    (cut0_2_10_us r 4 h13)
    (cut0_10_z_us r 10 2 h16)
    (cut5_0_z_10s r 0 h8)
    (cut5_4_z_us r 0 5 h19)
    (cut5_2_z_us r 0 4 h20)
    (cut5_10_z_us r 0 2 h14)
    (cut4_0_5_10s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_2_5_us r 4 h10)
    (cut4_10_5_us r 2 h7)
    (cut2_0_z_10s r 4 h12)
    (cut2_5_z_us r 4 0 h18)
    (cut2_4_z_5s r 4 h11)
    (cut2_10_z_us r 4 2 h15)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed23887 (r : Model) : Yes (asgn r) (seeds 23887) :=
  moveClause r 23887 (sparseMask 0x6900dd01450201024502810423043f0497050905990625063d066d06850a4f0ac30b410b8130b730b930d730db322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6553 r) rfl
  let h8 := neg h (eq6551 r) rfl
  let h9 := neg h (eq6536 r) rfl
  let h10 := neg h (eq6535 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h14)
    (cut0_4_z_5s r 1 h10)
    (cut0_3_z_us r 1 4 h18)
    (cut0_1_z_us r 1 3 h21)
    (cut5_0_z_us r 0 1 h22)
    (cut5_4_z_us r 0 5 h15)
    (cut5_3_z_us r 0 4 h16)
    (cut5_1_z_us r 0 3 h19)
    (cut4_0_5_us r 1 h9)
    (cut4_5_z_us r 5 0 h11)
    (cut4_3_5_us r 4 h5)
    (cut4_1_5_us r 3 h7)
    (cut3_0_z_us r 4 1 h23)
    (cut3_5_z_us r 4 0 h12)
    (cut3_4_z_5s r 4 h6)
    (cut3_1_z_us r 4 3 h20)
    (cut1_0_z_us r 3 1 h24)
    (cut1_5_z_us r 3 0 h13)
    (cut1_4_z_5s r 3 h8)
    (cut1_3_z_us r 3 4 h17)

theorem seed23888 (r : Model) : Yes (asgn r) (seeds 23888) :=
  moveClause r 23888 (sparseMask 0xa300dd014503150353038f0423045b04970509059906250655066d068509d10ad10b410b8130b730b930d930dd322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6552 r) rfl
  let h9 := neg h (eq6536 r) rfl
  let h10 := neg h (eq6535 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq164 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 4 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h14)
    (cut0_4_z_5s r 2 h10)
    (cut0_3_z_us r 2 4 h18)
    (cut0_2_z_us r 2 3 h21)
    (cut5_0_z_us r 0 2 h22)
    (cut5_4_z_us r 0 5 h15)
    (cut5_3_z_us r 0 4 h16)
    (cut5_2_z_us r 0 3 h19)
    (cut4_0_5_us r 2 h9)
    (cut4_5_z_us r 5 0 h11)
    (cut4_3_5_us r 4 h5)
    (cut4_2_5_us r 3 h7)
    (cut3_0_z_us r 4 2 h23)
    (cut3_5_z_us r 4 0 h12)
    (cut3_4_z_5s r 4 h6)
    (cut3_2_z_us r 4 3 h20)
    (cut2_0_z_us r 3 2 h24)
    (cut2_5_z_us r 3 0 h13)
    (cut2_4_z_5s r 3 h8)
    (cut2_3_z_us r 3 4 h17)

theorem seed23889 (r : Model) : Yes (asgn r) (seeds 23889) :=
  moveClause r 23889 (sparseMask 0x3d016d049704af0509059905b1066d0685069b07030745076f0af90b410b81307f308530df30e7322f323132af332b332d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6850 r) rfl
  let h6 := neg h (eq6849 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 4 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h11)
    (cut0_4_6_5s r h6)
    (cut0_3_6_us r 4 h13)
    (cut0_6_z_us r 6 3 h16)
    (cut5_0_z_6s r 0 h10)
    (cut5_4_z_us r 0 5 h21)
    (cut5_3_z_us r 0 4 h23)
    (cut5_6_z_us r 0 3 h14)
    (cut4_0_5_6s r h5)
    (cut4_5_z_us r 5 0 h18)
    (cut4_3_5_us r 4 h8)
    (cut4_6_5_us r 3 h7)
    (cut3_0_z_6s r 4 h12)
    (cut3_5_z_us r 4 0 h19)
    (cut3_4_z_5s r 4 h9)
    (cut3_6_z_us r 4 3 h15)
    (cut6_0_z_us r 3 6 h24)
    (cut6_5_z_us r 3 0 h17)
    (cut6_4_z_us r 3 5 h20)
    (cut6_3_z_us r 3 4 h22)

theorem seed23890 (r : Model) : Yes (asgn r) (seeds 23890) :=
  moveClause r 23890 (sparseMask 0x47018f049704c50509059905c7066d068506af07cb0807082d0b030b410b81308b309130e930f1322f323132b1332f3331) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6852 r) rfl
  let h6 := neg h (eq6851 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6564 r) rfl
  let h11 := neg h (eq6560 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 4 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h11)
    (cut0_4_7_5s r h6)
    (cut0_3_7_us r 4 h13)
    (cut0_7_z_us r 7 3 h16)
    (cut5_0_z_7s r 0 h10)
    (cut5_4_z_us r 0 5 h21)
    (cut5_3_z_us r 0 4 h23)
    (cut5_7_z_us r 0 3 h14)
    (cut4_0_5_7s r h5)
    (cut4_5_z_us r 5 0 h18)
    (cut4_3_5_us r 4 h8)
    (cut4_7_5_us r 3 h7)
    (cut3_0_z_7s r 4 h12)
    (cut3_5_z_us r 4 0 h19)
    (cut3_4_z_5s r 4 h9)
    (cut3_7_z_us r 4 3 h15)
    (cut7_0_z_us r 3 7 h24)
    (cut7_5_z_us r 3 0 h17)
    (cut7_4_z_us r 3 5 h20)
    (cut7_3_z_us r 3 4 h22)

theorem seed23891 (r : Model) : Yes (asgn r) (seeds 23891) :=
  moveClause r 23891 (sparseMask 0x1f00ff01c0049704ea059905ec066d068506d00913093d09570b110b410b8130a330a930fd3105322f323132b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 4 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h11)
    (cut0_4_9_5s r h6)
    (cut0_3_9_us r 4 h13)
    (cut0_9_z_us r 9 3 h16)
    (cut5_0_z_9s r 0 h10)
    (cut5_4_z_us r 0 5 h19)
    (cut5_3_z_us r 0 4 h20)
    (cut5_9_z_us r 0 3 h14)
    (cut4_0_5_9s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_9_5_us r 3 h7)
    (cut3_0_z_9s r 4 h12)
    (cut3_5_z_us r 4 0 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_0_z_up r 3 9 h21)
    (cut9_5_z_up r 3 0 h24)
    (cut9_4_z_up r 3 5 h23)
    (cut9_3_z_up r 3 4 h22)

theorem seed23892 (r : Model) : Yes (asgn r) (seeds 23892) :=
  moveClause r 23892 (sparseMask 0x2500ff04970599066d0685098509a909bf0b150b410b8130af30b53107310f322f323132b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 0 5 4 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h11)
    (cut0_4_10_5s r h6)
    (cut0_3_10_us r 4 h13)
    (cut0_10_z_us r 10 3 h16)
    (cut5_0_z_10s r 0 h10)
    (cut5_4_z_us r 0 5 h19)
    (cut5_3_z_us r 0 4 h20)
    (cut5_10_z_us r 0 3 h14)
    (cut4_0_5_10s r h5)
    (cut4_5_z_us r 5 0 h17)
    (cut4_3_5_us r 4 h8)
    (cut4_10_5_us r 3 h7)
    (cut3_0_z_10s r 4 h12)
    (cut3_5_z_us r 4 0 h18)
    (cut3_4_z_5s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_0_z_up r 3 10)
    (cut10_5_z_up r 3 0)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)

theorem seed23893 (r : Model) : Yes (asgn r) (seeds 23893) :=
  moveClause r 23893 (sparseMask 0x145016d01e502990509059905b106250685069b07030719076f0a4f0b590b81307b308130b730b93121312532af34e734e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7072 r) rfl
  let h6 := neg h (eq7071 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6590 r) rfl
  let h9 := neg h (eq6588 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 4 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h19)
    (cut0_4_z_5s r 1 h11)
    (cut0_6_z_us r 1 4 h16)
    (cut0_1_z_6s r 1 h13)
    (cut5_0_z_us r 0 1 h24)
    (cut5_4_z_us r 0 5 h21)
    (cut5_6_z_us r 0 4 h14)
    (cut5_1_z_6s r 0 h8)
    (cut4_0_5_us r 1 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut4_6_5_us r 4 h7)
    (cut4_1_5_6s r h5)
    (cut6_0_z_us r 4 1 h23)
    (cut6_5_z_us r 4 0 h17)
    (cut6_4_z_us r 4 5 h20)
    (cut6_1_z_us r 4 6 h22)
    (cut1_0_6_us r 1 h12)
    (cut1_5_6_us r 0 h9)
    (cut1_4_6_5s r h6)
    (cut1_6_z_us r 6 4 h15)

theorem seed23894 (r : Model) : Yes (asgn r) (seeds 23894) :=
  moveClause r 23894 (sparseMask 0x145016d02f903a70509059905b106250685069b0703072f076f09d10b590b81307d308330b730b93123312732af35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq382 r) rfl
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
  fiveTest r.q 0 5 4 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_4_z_5s r 2 h11)
    (cut0_6_z_us r 2 4 h16)
    (cut0_2_z_6s r 2 h13)
    (cut5_0_z_us r 0 2 h24)
    (cut5_4_z_us r 0 5 h21)
    (cut5_6_z_us r 0 4 h14)
    (cut5_2_z_6s r 0 h8)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut4_6_5_us r 4 h7)
    (cut4_2_5_6s r h5)
    (cut6_0_z_us r 4 2 h23)
    (cut6_5_z_us r 4 0 h17)
    (cut6_4_z_us r 4 5 h20)
    (cut6_2_z_us r 4 6 h22)
    (cut2_0_6_us r 2 h12)
    (cut2_5_6_us r 0 h9)
    (cut2_4_6_5s r h6)
    (cut2_6_z_us r 6 4 h15)

theorem seed23896 (r : Model) : Yes (asgn r) (seeds 23896) :=
  moveClause r 23896 (sparseMask 0x47018f0509059905b105c70685069b06af076f078107b5083d0b590b8130e930f13129312b313132af332f3331334135cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6852 r) rfl
  let h8 := neg h (eq6851 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6592 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h14)
    (cut0_4_7_5s r h8)
    (cut0_6_7_us r 4 h12)
    (cut0_7_z_6s r 7 h11)
    (cut5_0_z_7s r 0 h13)
    (cut5_4_z_us r 0 5 h23)
    (cut5_6_z_us r 0 4 h17)
    (cut5_7_z_6s r 0 h6)
    (cut4_0_5_7s r h7)
    (cut4_5_z_us r 5 0 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_7_5_6s r h5)
    (cut6_0_z_7s r 4 h10)
    (cut6_5_z_us r 4 0 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_7_z_us r 4 6 h15)
    (cut7_0_z_us r 6 7 h24)
    (cut7_5_z_us r 6 0 h18)
    (cut7_4_z_us r 6 5 h21)
    (cut7_6_z_us r 6 4 h16)

theorem seed23898 (r : Model) : Yes (asgn r) (seeds 23898) :=
  moveClause r 23898 (sparseMask 0x5101ab0509059905b105db0685069b06c1076f0791086908e30b590b8130f330fb31333135313b32af33333335334535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq6862 r) rfl
  let h7 := neg h (eq6854 r) rfl
  let h8 := neg h (eq6853 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_4_8_5s r h8)
    (cut0_6_8_us r 4 h12)
    (cut0_8_z_6s r 8 h11)
    (cut5_0_z_8s r 0 h13)
    (cut5_4_z_us r 0 5 h23)
    (cut5_6_z_us r 0 4 h17)
    (cut5_8_z_6s r 0 h6)
    (cut4_0_5_8s r h7)
    (cut4_5_z_us r 5 0 h20)
    (cut4_6_5_us r 4 h9)
    (cut4_8_5_6s r h5)
    (cut6_0_z_8s r 4 h10)
    (cut6_5_z_us r 4 0 h19)
    (cut6_4_z_us r 4 5 h22)
    (cut6_8_z_us r 4 6 h15)
    (cut8_0_z_us r 6 8 h24)
    (cut8_5_z_us r 6 0 h18)
    (cut8_4_z_us r 6 5 h21)
    (cut8_6_z_us r 6 4 h16)

theorem seed23901 (r : Model) : Yes (asgn r) (seeds 23901) :=
  moveClause r 23901 (sparseMask 0x1f00ff01c0059905b105ec0685069b06d0076f079e090109610b590b8130fd3105313d313f314532af33373339334935d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7189 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6856 r) rfl
  let h8 := neg h (eq6855 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 5 4 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h14)
    (cut0_4_9_5s r h8)
    (cut0_6_9_us r 4 h12)
    (cut0_9_z_6s r 9 h11)
    (cut5_0_z_9s r 0 h13)
    (cut5_4_z_us r 0 5 h20)
    (cut5_6_z_us r 0 4 h16)
    (cut5_9_z_6s r 0 h6)
    (cut4_0_5_9s r h7)
    (cut4_5_z_us r 5 0 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_9_5_6s r h5)
    (cut6_0_z_9s r 4 h10)
    (cut6_5_z_us r 4 0 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_9_z_us r 4 6 h15)
    (cut9_0_z_up r 6 9 h21)
    (cut9_5_z_up r 6 0 h23)
    (cut9_4_z_up r 6 5 h22)
    (cut9_6_z_up r 6 4 h24)

theorem seed23903 (r : Model) : Yes (asgn r) (seeds 23903) :=
  moveClause r 23903 (sparseMask 0x2500ff059905b10685069b076f097509c70b590b813107310f31473149314f32af333b333d334d35d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7190 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6858 r) rfl
  let h8 := neg h (eq6857 r) rfl
  let h9 := neg h (eq6787 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 0 5 4 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h14)
    (cut0_4_10_5s r h8)
    (cut0_6_10_us r 4 h12)
    (cut0_10_z_6s r 10 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_4_z_us r 0 5 h20)
    (cut5_6_z_us r 0 4 h16)
    (cut5_10_z_6s r 0 h6)
    (cut4_0_5_10s r h7)
    (cut4_5_z_us r 5 0 h18)
    (cut4_6_5_us r 4 h9)
    (cut4_10_5_6s r h5)
    (cut6_0_z_10s r 4 h10)
    (cut6_5_z_us r 4 0 h17)
    (cut6_4_z_us r 4 5 h19)
    (cut6_10_z_us r 4 6 h15)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)

theorem seed23904 (r : Model) : Yes (asgn r) (seeds 23904) :=
  moveClause r 23904 (sparseMask 0x145018f02ff03bd0509059905c70625068506af07cb07f3082d09d10b630b813089308f30b730b93163316732b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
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
  fiveTest r.q 0 5 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_4_z_5s r 2 h11)
    (cut0_7_z_us r 2 4 h16)
    (cut0_2_z_7s r 2 h13)
    (cut5_0_z_us r 0 2 h24)
    (cut5_4_z_us r 0 5 h21)
    (cut5_7_z_us r 0 4 h14)
    (cut5_2_z_7s r 0 h8)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut4_7_5_us r 4 h7)
    (cut4_2_5_7s r h5)
    (cut7_0_z_us r 4 2 h23)
    (cut7_5_z_us r 4 0 h17)
    (cut7_4_z_us r 4 5 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut2_0_7_us r 2 h12)
    (cut2_5_7_us r 0 h9)
    (cut2_4_7_5s r h6)
    (cut2_7_z_us r 7 4 h15)

theorem seed23906 (r : Model) : Yes (asgn r) (seeds 23906) :=
  moveClause r 23906 (sparseMask 0x3d018f0509059905c7068506af06ed0781082d083d0b630b8130df30e73129312b313132b132cb332b332d3351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 4 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_4_6_5s r h9)
    (cut0_7_6_us r 4 h13)
    (cut0_6_z_7s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_4_z_us r 0 5 h23)
    (cut5_7_z_us r 0 4 h18)
    (cut5_6_z_7s r 0 h7)
    (cut4_0_5_6s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut4_7_5_us r 4 h11)
    (cut4_6_5_7s r h5)
    (cut7_0_z_us r 4 6 h24)
    (cut7_5_z_us r 4 0 h20)
    (cut7_4_z_us r 4 5 h22)
    (cut7_6_z_us r 4 7 h19)
    (cut6_0_7_us r 6 h12)
    (cut6_5_7_us r 0 h6)
    (cut6_4_7_us r 5 h10)
    (cut6_7_z_us r 7 4 h17)

theorem seed23908 (r : Model) : Yes (asgn r) (seeds 23908) :=
  moveClause r 23908 (sparseMask 0x5101ab0509059905c705db068506af06c1082d084b086d08ef0b630b8130f330fb31713173317932b133333335335735d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6854 r) rfl
  let h8 := neg h (eq6853 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq836 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_4_8_5s r h8)
    (cut0_7_8_us r 4 h12)
    (cut0_8_z_7s r 8 h11)
    (cut5_0_z_8s r 0 h13)
    (cut5_4_z_us r 0 5 h23)
    (cut5_7_z_us r 0 4 h17)
    (cut5_8_z_7s r 0 h6)
    (cut4_0_5_8s r h7)
    (cut4_5_z_us r 5 0 h20)
    (cut4_7_5_us r 4 h9)
    (cut4_8_5_7s r h5)
    (cut7_0_z_8s r 4 h10)
    (cut7_5_z_us r 4 0 h19)
    (cut7_4_z_us r 4 5 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_5_z_us r 7 0 h18)
    (cut8_4_z_us r 7 5 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed23911 (r : Model) : Yes (asgn r) (seeds 23911) :=
  moveClause r 23911 (sparseMask 0x2500ff059905c7068506af082d097909cd0b630b813107310f31853187318d32b1333b333d335f35dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7194 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6858 r) rfl
  let h8 := neg h (eq6857 r) rfl
  let h9 := neg h (eq6788 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 0 5 4 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h14)
    (cut0_4_10_5s r h8)
    (cut0_7_10_us r 4 h12)
    (cut0_10_z_7s r 10 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_4_z_us r 0 5 h20)
    (cut5_7_z_us r 0 4 h16)
    (cut5_10_z_7s r 0 h6)
    (cut4_0_5_10s r h7)
    (cut4_5_z_us r 5 0 h18)
    (cut4_7_5_us r 4 h9)
    (cut4_10_5_7s r h5)
    (cut7_0_z_10s r 4 h10)
    (cut7_5_z_us r 4 0 h17)
    (cut7_4_z_us r 4 5 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)

theorem seed23912 (r : Model) : Yes (asgn r) (seeds 23912) :=
  moveClause r 23912 (sparseMask 0x14501ab030503d10509059905db0625068506c1087d08a108d509d10b6b0b813095309b30b730b931a131a532b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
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
  fiveTest r.q 0 5 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_4_z_5s r 2 h11)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h13)
    (cut5_0_z_us r 0 2 h24)
    (cut5_4_z_us r 0 5 h21)
    (cut5_8_z_us r 0 4 h14)
    (cut5_2_z_8s r 0 h8)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h18)
    (cut4_8_5_us r 4 h7)
    (cut4_2_5_8s r h5)
    (cut8_0_z_us r 4 2 h23)
    (cut8_5_z_us r 4 0 h17)
    (cut8_4_z_us r 4 5 h20)
    (cut8_2_z_us r 4 8 h22)
    (cut2_0_8_us r 2 h12)
    (cut2_5_8_us r 0 h9)
    (cut2_4_8_5s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed23914 (r : Model) : Yes (asgn r) (seeds 23914) :=
  moveClause r 23914 (sparseMask 0x3d01ab0509059905db068506c106f3079108d508e30b6b0b8130df30e731333135313b32b332d9332b332d3363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_4_6_5s r h9)
    (cut0_8_6_us r 4 h13)
    (cut0_6_z_8s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_4_z_us r 0 5 h23)
    (cut5_8_z_us r 0 4 h18)
    (cut5_6_z_8s r 0 h7)
    (cut4_0_5_6s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_6_5_8s r h5)
    (cut8_0_z_us r 4 6 h24)
    (cut8_5_z_us r 4 0 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_6_z_us r 4 8 h19)
    (cut6_0_8_us r 6 h12)
    (cut6_5_8_us r 0 h6)
    (cut6_4_8_us r 5 h10)
    (cut6_8_z_us r 8 4 h17)

theorem seed23916 (r : Model) : Yes (asgn r) (seeds 23916) :=
  moveClause r 23916 (sparseMask 0x4701ab0509059905db068506c107bb084b08d508ef0b6b0b8130e930f131713173317932b332dd332f33313369336b35e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6852 r) rfl
  let h9 := neg h (eq6851 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h16)
    (cut0_4_7_5s r h9)
    (cut0_8_7_us r 4 h13)
    (cut0_7_z_8s r 7 h14)
    (cut5_0_z_7s r 0 h15)
    (cut5_4_z_us r 0 5 h23)
    (cut5_8_z_us r 0 4 h18)
    (cut5_7_z_8s r 0 h7)
    (cut4_0_5_7s r h8)
    (cut4_5_z_us r 5 0 h21)
    (cut4_8_5_us r 4 h11)
    (cut4_7_5_8s r h5)
    (cut8_0_z_us r 4 7 h24)
    (cut8_5_z_us r 4 0 h20)
    (cut8_4_z_us r 4 5 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut7_0_8_us r 7 h12)
    (cut7_5_8_us r 0 h6)
    (cut7_4_8_us r 5 h10)
    (cut7_8_z_us r 8 4 h17)

theorem seed23918 (r : Model) : Yes (asgn r) (seeds 23918) :=
  moveClause r 23918 (sparseMask 0x1f00ff01aa01c0059905db05ec068506c106d008d508f60909096e0b6b0b8130fd310531b731b932b333373339336f35e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7197 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6856 r) rfl
  let h8 := neg h (eq6855 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 5 4 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h13)
    (cut0_4_9_5s r h8)
    (cut0_8_9_us r 4 h11)
    (cut0_9_z_8s r 9 h10)
    (cut5_0_z_9s r 0 h12)
    (cut5_4_z_us r 0 5 h18)
    (cut5_8_z_us r 0 4 h14)
    (cut5_9_z_8s r 0 h6)
    (cut4_0_5_9s r h7)
    (cut4_5_z_us r 5 0 h16)
    (cut4_8_5_us r 4 h9)
    (cut4_9_5_8s r h5)
    (cut8_0_z_9p r 4 h19)
    (cut8_5_z_us r 4 0 h15)
    (cut8_4_z_us r 4 5 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_5_z_up r 8 0 h22)
    (cut9_4_z_up r 8 5 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed23920 (r : Model) : Yes (asgn r) (seeds 23920) :=
  moveClause r 23920 (sparseMask 0x2500ff01a6059905db068506c108d5097d09d00b6b0b813107310f31bf31c132b3333b333d337335e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7198 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6858 r) rfl
  let h8 := neg h (eq6857 r) rfl
  let h9 := neg h (eq6789 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq718 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 5 4 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_4_10_5s r h8)
    (cut0_8_10_us r 4 h11)
    (cut0_10_z_8s r 10 h10)
    (cut5_0_z_10s r 0 h12)
    (cut5_4_z_us r 0 5 h18)
    (cut5_8_z_us r 0 4 h14)
    (cut5_10_z_8s r 0 h6)
    (cut4_0_5_10s r h7)
    (cut4_5_z_us r 5 0 h16)
    (cut4_8_5_us r 4 h9)
    (cut4_10_5_8s r h5)
    (cut8_0_z_10p r 4 h19)
    (cut8_5_z_us r 4 0 h15)
    (cut8_4_z_us r 4 5 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)

theorem seed23925 (r : Model) : Yes (asgn r) (seeds 23925) :=
  moveClause r 23925 (sparseMask 0x2500ff059905ec068506d0095709810b710b813107310f31f331f532b5333b333d338735ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6858 r) rfl
  let h8 := neg h (eq6857 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 5 4 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_4_10_5s r h8)
    (cut0_9_10_us r 4 h11)
    (cut0_10_z_9s r 10 h10)
    (cut5_0_z_10s r 0 h12)
    (cut5_4_z_us r 0 5 h16)
    (cut5_9_z_us r 0 4 h14)
    (cut5_10_z_9s r 0 h6)
    (cut4_0_5_10s r h7)
    (cut4_5_z_us r 5 0 h15)
    (cut4_9_5_us r 4 h9)
    (cut4_10_5_9s r h5)
    (cut9_0_z_10p r 4)
    (cut9_5_z_up r 4 0 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_5_z_up r 9 0)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed23930 (r : Model) : Yes (asgn r) (seeds 23930) :=
  moveClause r 23930 (sparseMask 0xa30145016d01e502990315038f03a706250655069b06e7076f09d109e30b81307b308130e130e330e531213125323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 6 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 2 0 h17)
    (cut0_6_z_5s r 2 h11)
    (cut0_1_z_6s r 2 h13)
    (cut0_2_z_us r 2 1 h20)
    (cut5_0_z_us r 0 2 h23)
    (cut5_6_z_us r 0 5 h14)
    (cut5_1_z_6s r 0 h7)
    (cut5_2_z_us r 0 1 h19)
    (cut6_0_z_us r 5 2 h22)
    (cut6_5_z_us r 5 0 h15)
    (cut6_1_z_us r 5 6 h21)
    (cut6_2_z_us r 5 1 h18)
    (cut1_0_6_us r 2 h12)
    (cut1_5_6_us r 0 h8)
    (cut1_6_z_5s r 6 h10)
    (cut1_2_6_us r 1 h6)
    (cut2_0_z_us r 1 2 h24)
    (cut2_5_z_us r 1 0 h16)
    (cut2_6_z_5s r 1 h9)
    (cut2_1_z_6s r 1 h5)

theorem seed23931 (r : Model) : Yes (asgn r) (seeds 23931) :=
  moveClause r 23931 (sparseMask 0xdd0145016d01e502990423049704af0625066d069b06e7076f09e909f90b81307b308130e130e331113115312131253233) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6725 r) rfl
  let h6 := neg h (eq6590 r) rfl
  let h7 := neg h (eq6588 r) rfl
  let h8 := neg h (eq6582 r) rfl
  let h9 := neg h (eq6580 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 6 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 3 0 h17)
    (cut0_6_z_5s r 3 h11)
    (cut0_1_z_6s r 3 h13)
    (cut0_3_z_us r 3 1 h20)
    (cut5_0_z_us r 0 3 h23)
    (cut5_6_z_us r 0 5 h14)
    (cut5_1_z_6s r 0 h6)
    (cut5_3_z_us r 0 1 h19)
    (cut6_0_z_us r 5 3 h22)
    (cut6_5_z_us r 5 0 h15)
    (cut6_1_z_us r 5 6 h21)
    (cut6_3_z_us r 5 1 h18)
    (cut1_0_6_us r 3 h12)
    (cut1_5_6_us r 0 h7)
    (cut1_6_z_5s r 6 h10)
    (cut1_3_6_us r 1 h9)
    (cut3_0_z_us r 1 3 h24)
    (cut3_5_z_us r 1 0 h16)
    (cut3_6_z_5s r 1 h5)
    (cut3_1_z_6s r 1 h8)

theorem seed23932 (r : Model) : Yes (asgn r) (seeds 23932) :=
  moveClause r 23932 (sparseMask 0x1170145016d01e50299052b059905b106250685069b06e7076f09fd0a0d0b81307b308130e130e33119311d3121312532af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6590 r) rfl
  let h7 := neg h (eq6588 r) rfl
  let h8 := neg h (eq6586 r) rfl
  let h9 := neg h (eq6584 r) rfl
  let h10 := neg h (eq6557 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6508 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 5 6 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h17)
    (cut0_6_z_5s r 4 h11)
    (cut0_1_z_6s r 4 h13)
    (cut0_4_z_us r 4 1 h20)
    (cut5_0_z_us r 0 4 h23)
    (cut5_6_z_us r 0 5 h14)
    (cut5_1_z_6s r 0 h6)
    (cut5_4_z_us r 0 1 h19)
    (cut6_0_z_us r 5 4 h22)
    (cut6_5_z_us r 5 0 h15)
    (cut6_1_z_us r 5 6 h21)
    (cut6_4_z_us r 5 1 h18)
    (cut1_0_6_us r 4 h12)
    (cut1_5_6_us r 0 h7)
    (cut1_6_z_5s r 6 h10)
    (cut1_4_6_us r 1 h9)
    (cut4_0_z_us r 1 4 h24)
    (cut4_5_z_us r 1 0 h16)
    (cut4_6_z_5s r 1 h5)
    (cut4_1_z_6s r 1 h8)

theorem seed23933 (r : Model) : Yes (asgn r) (seeds 23933) :=
  moveClause r 23933 (sparseMask 0x1170145016d02f903a7052b059905b106250685069b06e7076f09fd0a7d0b81307d308330e130e5311b311f3123312732af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6787 r) rfl
  let h6 := neg h (eq6591 r) rfl
  let h7 := neg h (eq6589 r) rfl
  let h8 := neg h (eq6587 r) rfl
  let h9 := neg h (eq6585 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 5 6 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h17)
    (cut0_6_z_5s r 4 h11)
    (cut0_2_z_6s r 4 h13)
    (cut0_4_z_us r 4 2 h20)
    (cut5_0_z_us r 0 4 h23)
    (cut5_6_z_us r 0 5 h14)
    (cut5_2_z_6s r 0 h6)
    (cut5_4_z_us r 0 2 h19)
    (cut6_0_z_us r 5 4 h22)
    (cut6_5_z_us r 5 0 h15)
    (cut6_2_z_us r 5 6 h21)
    (cut6_4_z_us r 5 2 h18)
    (cut2_0_6_us r 4 h12)
    (cut2_5_6_us r 0 h7)
    (cut2_6_z_5s r 6 h10)
    (cut2_4_6_us r 2 h9)
    (cut4_0_z_us r 2 4 h24)
    (cut4_5_z_us r 2 0 h16)
    (cut4_6_z_5s r 2 h5)
    (cut4_2_z_6s r 2 h8)

theorem seed23934 (r : Model) : Yes (asgn r) (seeds 23934) :=
  moveClause r 23934 (sparseMask 0x5101ab02f903a703d1069b06c106e7076f0791087d08d508e30aa90b8130e530f330fb312331273139313b334333a133a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq6909 r) rfl
  let h6 := neg h (eq6908 r) rfl
  let h7 := neg h (eq6861 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 6 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h13)
    (cut0_6_8_5s r h7)
    (cut0_2_8_6s r h6)
    (cut0_8_z_us r 8 2 h17)
    (cut5_0_z_8s r 0 h12)
    (cut5_6_z_us r 0 5 h19)
    (cut5_2_z_6s r 0 h10)
    (cut5_8_z_us r 0 2 h16)
    (cut6_0_z_8s r 5 h8)
    (cut6_5_z_us r 5 0 h21)
    (cut6_2_z_us r 5 6 h23)
    (cut6_8_z_us r 5 2 h15)
    (cut2_0_6_8s r h5)
    (cut2_5_6_us r 0 h11)
    (cut2_6_z_5s r 6 h14)
    (cut2_8_6_us r 2 h9)
    (cut8_0_z_us r 2 8 h24)
    (cut8_5_z_us r 2 0 h20)
    (cut8_6_z_us r 2 5 h18)
    (cut8_2_z_us r 2 6 h22)

theorem seed23935 (r : Model) : Yes (asgn r) (seeds 23935) :=
  moveClause r 23935 (sparseMask 0xa30145016d0315038f03a7040704af06250655069b06e7076f09d10ad10b81307f308530e130e531133117323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6583 r) rfl
  let h9 := neg h (eq6581 r) rfl
  let h10 := neg h (eq6558 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 6 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h17)
    (cut0_6_z_5s r 2 h11)
    (cut0_3_z_6s r 2 h13)
    (cut0_2_z_us r 2 3 h21)
    (cut5_0_z_us r 0 2 h23)
    (cut5_6_z_us r 0 5 h14)
    (cut5_3_z_6s r 0 h5)
    (cut5_2_z_us r 0 3 h20)
    (cut6_0_z_us r 5 2 h22)
    (cut6_5_z_us r 5 0 h15)
    (cut6_3_z_us r 5 6 h18)
    (cut6_2_z_us r 5 3 h19)
    (cut3_0_6_us r 2 h12)
    (cut3_5_6_us r 0 h6)
    (cut3_6_z_5s r 6 h7)
    (cut3_2_6_us r 3 h8)
    (cut2_0_z_us r 3 2 h24)
    (cut2_5_z_us r 3 0 h16)
    (cut2_6_z_5s r 3 h10)
    (cut2_3_z_6s r 3 h9)

theorem seed23936 (r : Model) : Yes (asgn r) (seeds 23936) :=
  moveClause r 23936 (sparseMask 0x145016d018f01eb02af0625069b06af06e7076f078107b5083d0a4f0b813087308d30e1312b312d31613165316d334134ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6622 r) rfl
  let h9 := neg h (eq6620 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6514 r) rfl
  let h14 := neg h (eq6511 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h20)
    (cut0_6_z_5s r 1 h12)
    (cut0_7_z_6s r 1 h11)
    (cut0_1_z_7s r 1 h14)
    (cut5_0_z_us r 0 1 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_7_z_6s r 0 h6)
    (cut5_1_z_7s r 0 h8)
    (cut6_0_z_us r 5 1 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut6_1_z_7s r 5 h7)
    (cut7_0_z_us r 6 1 h22)
    (cut7_5_z_us r 6 0 h18)
    (cut7_6_z_us r 6 5 h16)
    (cut7_1_z_us r 6 7 h21)
    (cut1_0_7_us r 1 h13)
    (cut1_5_7_us r 0 h9)
    (cut1_6_7_5s r h5)
    (cut1_7_z_6s r 7 h10)

theorem seed23937 (r : Model) : Yes (asgn r) (seeds 23937) :=
  moveClause r 23937 (sparseMask 0x145016d018f040d04c50625069b06af06e7076f078107b5083d09e90b81308b309130e1312b32493259325b325f334135a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6516 r) rfl
  let h14 := neg h (eq6513 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h20)
    (cut0_6_z_5s r 3 h12)
    (cut0_7_z_6s r 3 h11)
    (cut0_3_z_7s r 3 h14)
    (cut5_0_z_us r 0 3 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_7_z_6s r 0 h6)
    (cut5_3_z_7s r 0 h8)
    (cut6_0_z_us r 5 3 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut6_3_z_7s r 5 h7)
    (cut7_0_z_us r 6 3 h22)
    (cut7_5_z_us r 6 0 h18)
    (cut7_6_z_us r 6 5 h16)
    (cut7_3_z_us r 6 7 h21)
    (cut3_0_7_us r 3 h13)
    (cut3_5_7_us r 0 h9)
    (cut3_6_7_5s r h5)
    (cut3_7_z_6s r 7 h10)

theorem seed23938 (r : Model) : Yes (asgn r) (seeds 23938) :=
  moveClause r 23938 (sparseMask 0x145016d018f051505c70625069b06af06e7076f078107b5083d09fd0b8130bf30c130e1312b32bd32c532c732cb334135d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6540 r) rfl
  let h14 := neg h (eq6539 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h20)
    (cut0_6_z_5s r 4 h12)
    (cut0_7_z_6s r 4 h11)
    (cut0_4_z_7s r 4 h14)
    (cut5_0_z_us r 0 4 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_7_z_6s r 0 h6)
    (cut5_4_z_7s r 0 h8)
    (cut6_0_z_us r 5 4 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut6_4_z_7s r 5 h7)
    (cut7_0_z_us r 6 4 h22)
    (cut7_5_z_us r 6 0 h18)
    (cut7_6_z_us r 6 5 h16)
    (cut7_4_z_us r 6 7 h21)
    (cut4_0_7_us r 4 h13)
    (cut4_5_7_us r 0 h9)
    (cut4_6_7_5s r h5)
    (cut4_7_z_6s r 7 h10)

theorem seed23939 (r : Model) : Yes (asgn r) (seeds 23939) :=
  moveClause r 23939 (sparseMask 0x5101ab069b06af06c106e7076f0781079107b5083d084b086d08ef0b8130f330fb313b3173317933413343335733dd33df) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6939 r) rfl
  let h6 := neg h (eq6938 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_6_8_5s r h8)
    (cut0_7_8_6s r h6)
    (cut0_8_z_7s r 8 h11)
    (cut5_0_z_8s r 0 h13)
    (cut5_6_z_us r 0 5 h20)
    (cut5_7_z_6s r 0 h9)
    (cut5_8_z_7s r 0 h7)
    (cut6_0_z_8s r 5 h12)
    (cut6_5_z_us r 5 0 h23)
    (cut6_7_z_us r 5 6 h17)
    (cut6_8_z_7s r 5 h5)
    (cut7_0_z_8s r 6 h10)
    (cut7_5_z_us r 6 0 h22)
    (cut7_6_z_us r 6 5 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_5_z_us r 7 0 h21)
    (cut8_6_z_us r 7 5 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed23940 (r : Model) : Yes (asgn r) (seeds 23940) :=
  moveClause r 23940 (sparseMask 0x145016d01ab01f102c30625069b06c106e7076f0791086908e30a4f0b813093309930e131353137319f31a331ab33453513) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7093 r) rfl
  let h6 := neg h (eq6862 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h20)
    (cut0_6_z_5s r 1 h12)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h14)
    (cut5_0_z_us r 0 1 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_8_z_6s r 0 h6)
    (cut5_1_z_8s r 0 h8)
    (cut6_0_z_us r 5 1 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut6_1_z_8s r 5 h7)
    (cut8_0_z_us r 6 1 h22)
    (cut8_5_z_us r 6 0 h18)
    (cut8_6_z_us r 6 5 h16)
    (cut8_1_z_us r 6 8 h21)
    (cut1_0_8_us r 1 h13)
    (cut1_5_8_us r 0 h9)
    (cut1_6_8_5s r h5)
    (cut1_8_z_6s r 8 h10)

theorem seed23941 (r : Model) : Yes (asgn r) (seeds 23941) :=
  moveClause r 23941 (sparseMask 0x145016d01ab030503d10625069b06c106e7076f0791086908e309d10b813095309b30e13135313931a131a531ad3345356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq6862 r) rfl
  let h7 := neg h (eq6658 r) rfl
  let h8 := neg h (eq6654 r) rfl
  let h9 := neg h (eq6652 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h20)
    (cut0_6_z_5s r 2 h12)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h14)
    (cut5_0_z_us r 0 2 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_8_z_6s r 0 h6)
    (cut5_2_z_8s r 0 h8)
    (cut6_0_z_us r 5 2 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut6_2_z_8s r 5 h7)
    (cut8_0_z_us r 6 2 h22)
    (cut8_5_z_us r 6 0 h18)
    (cut8_6_z_us r 6 5 h16)
    (cut8_2_z_us r 6 8 h21)
    (cut2_0_8_us r 2 h13)
    (cut2_5_8_us r 0 h9)
    (cut2_6_8_5s r h5)
    (cut2_8_z_6s r 8 h10)

theorem seed23942 (r : Model) : Yes (asgn r) (seeds 23942) :=
  moveClause r 23942 (sparseMask 0x145016d01ab041304d90625069b06c106e7076f0791086908e309e90b813097309d30e13135324b326f32713275334535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7171 r) rfl
  let h6 := neg h (eq6862 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h20)
    (cut0_6_z_5s r 3 h12)
    (cut0_8_z_6s r 3 h11)
    (cut0_3_z_8s r 3 h14)
    (cut5_0_z_us r 0 3 h24)
    (cut5_6_z_us r 0 5 h17)
    (cut5_8_z_6s r 0 h6)
    (cut5_3_z_8s r 0 h8)
    (cut6_0_z_us r 5 3 h23)
    (cut6_5_z_us r 5 0 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut6_3_z_8s r 5 h7)
    (cut8_0_z_us r 6 3 h22)
    (cut8_5_z_us r 6 0 h18)
    (cut8_6_z_us r 6 5 h16)
    (cut8_3_z_us r 6 8 h21)
    (cut3_0_8_us r 3 h13)
    (cut3_5_8_us r 0 h9)
    (cut3_6_8_5s r h5)
    (cut3_8_z_6s r 8 h10)

theorem seed23943 (r : Model) : Yes (asgn r) (seeds 23943) :=
  moveClause r 23943 (sparseMask 0x4701ab069b06c106e7076f079107bb084b086908e308ef0b8130e930f1313131713179333f33453369336b33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6862 r) rfl
  let h11 := neg h (eq6859 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h16)
    (cut0_6_7_5s r h11)
    (cut0_8_7_6s r h7)
    (cut0_7_z_8s r 7 h13)
    (cut5_0_z_7s r 0 h15)
    (cut5_6_z_us r 0 5 h21)
    (cut5_8_z_6s r 0 h10)
    (cut5_7_z_8s r 0 h9)
    (cut6_0_z_7s r 5 h14)
    (cut6_5_z_us r 5 0 h23)
    (cut6_8_z_us r 5 6 h18)
    (cut6_7_z_8s r 5 h6)
    (cut8_0_z_us r 6 7 h24)
    (cut8_5_z_us r 6 0 h22)
    (cut8_6_z_us r 6 5 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_0_8_us r 7 h12)
    (cut7_5_8_us r 0 h8)
    (cut7_6_8_us r 5 h5)
    (cut7_8_z_us r 8 6 h17)

theorem seed23944 (r : Model) : Yes (asgn r) (seeds 23944) :=
  moveClause r 23944 (sparseMask 0x6501a6069b06c106e7076f0791086908e3097d09d00b813107310f314f31c13345334b337333f333f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6950 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6865 r) rfl
  let h9 := neg h (eq6862 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_6_10_5s r h8)
    (cut0_8_10_6s r h6)
    (cut0_10_z_8s r 10 h10)
    (cut5_0_z_10s r 0 h12)
    (cut5_6_z_us r 0 5 h16)
    (cut5_8_z_6s r 0 h9)
    (cut5_10_z_8s r 0 h7)
    (cut6_0_z_10s r 5 h11)
    (cut6_5_z_us r 5 0 h18)
    (cut6_8_z_us r 5 6 h14)
    (cut6_10_z_8s r 5 h5)
    (cut8_0_z_10p r 6 h19)
    (cut8_5_z_us r 6 0 h17)
    (cut8_6_z_us r 6 5 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)

theorem seed23945 (r : Model) : Yes (asgn r) (seeds 23945) :=
  moveClause r 23945 (sparseMask 0x145016d01c0030b03e20625069b06d006e7076f079e0901096109d10b8130a130a730e1313f314331d931dd31e53349357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6686 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 5 6 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h18)
    (cut0_6_z_5s r 2 h12)
    (cut0_9_z_6s r 2 h11)
    (cut0_2_z_9s r 2 h14)
    (cut5_0_z_us r 0 2 h20)
    (cut5_6_z_us r 0 5 h16)
    (cut5_9_z_6s r 0 h6)
    (cut5_2_z_9s r 0 h8)
    (cut6_0_z_us r 5 2 h19)
    (cut6_5_z_us r 5 0 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut6_2_z_9s r 5 h7)
    (cut9_0_z_up r 6 2 h21)
    (cut9_5_z_up r 6 0 h23)
    (cut9_6_z_up r 6 5 h24)
    (cut9_2_z_up r 6 9 h22)
    (cut2_0_9_us r 2 h13)
    (cut2_5_9_us r 0 h9)
    (cut2_6_9_5s r h5)
    (cut2_9_z_6s r 9 h10)

theorem seed23946 (r : Model) : Yes (asgn r) (seeds 23946) :=
  moveClause r 23946 (sparseMask 0x145016d01fd0625069b06e7076f097509c70a4f0b8130ab30b130e13149314b320b320f3217334d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h18)
    (cut0_6_z_5s r 1 h12)
    (cut0_10_z_6s r 1 h11)
    (cut0_1_z_10s r 1 h14)
    (cut5_0_z_us r 0 1 h20)
    (cut5_6_z_us r 0 5 h16)
    (cut5_10_z_6s r 0 h6)
    (cut5_1_z_10s r 0 h8)
    (cut6_0_z_us r 5 1 h19)
    (cut6_5_z_us r 5 0 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_1_z_10s r 5 h7)
    (cut10_0_z_up r 6 1)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_1_z_up r 6 10)
    (cut1_0_10_us r 1 h13)
    (cut1_5_10_us r 0 h9)
    (cut1_6_10_5s r h5)
    (cut1_10_z_6s r 10 h10)

theorem seed23947 (r : Model) : Yes (asgn r) (seeds 23947) :=
  moveClause r 23947 (sparseMask 0x145016d03110625069b06e7076f097509c709d10b8130ad30b330e13149314d320d32113219334d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h18)
    (cut0_6_z_5s r 2 h12)
    (cut0_10_z_6s r 2 h11)
    (cut0_2_z_10s r 2 h14)
    (cut5_0_z_us r 0 2 h20)
    (cut5_6_z_us r 0 5 h16)
    (cut5_10_z_6s r 0 h6)
    (cut5_2_z_10s r 0 h8)
    (cut6_0_z_us r 5 2 h19)
    (cut6_5_z_us r 5 0 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_2_z_10s r 5 h7)
    (cut10_0_z_up r 6 2)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_2_z_up r 6 10)
    (cut2_0_10_us r 2 h13)
    (cut2_5_10_us r 0 h9)
    (cut2_6_10_5s r h5)
    (cut2_10_z_6s r 10 h10)

theorem seed23948 (r : Model) : Yes (asgn r) (seeds 23948) :=
  moveClause r 23948 (sparseMask 0x145016d041f0625069b06e7076f097509c709e90b8130af30b530e13149324f329f32a132a5334d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6556 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h18)
    (cut0_6_z_5s r 3 h12)
    (cut0_10_z_6s r 3 h11)
    (cut0_3_z_10s r 3 h14)
    (cut5_0_z_us r 0 3 h20)
    (cut5_6_z_us r 0 5 h16)
    (cut5_10_z_6s r 0 h6)
    (cut5_3_z_10s r 0 h8)
    (cut6_0_z_us r 5 3 h19)
    (cut6_5_z_us r 5 0 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut6_3_z_10s r 5 h7)
    (cut10_0_z_up r 6 3)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_3_z_up r 6 10)
    (cut3_0_10_us r 3 h13)
    (cut3_5_10_us r 0 h9)
    (cut3_6_10_5s r h5)
    (cut3_10_z_6s r 10 h10)

theorem seed23949 (r : Model) : Yes (asgn r) (seeds 23949) :=
  moveClause r 23949 (sparseMask 0x47069b06e7076f07c7097509c709cd0b8130e930f131313185318d333f334d33913393340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6859 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 0 5 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h16)
    (cut0_6_7_5s r h11)
    (cut0_10_7_6s r h7)
    (cut0_7_z_10s r 7 h13)
    (cut5_0_z_7s r 0 h15)
    (cut5_6_z_us r 0 5 h19)
    (cut5_10_z_6s r 0 h10)
    (cut5_7_z_10s r 0 h9)
    (cut6_0_z_7s r 5 h14)
    (cut6_5_z_us r 5 0 h20)
    (cut6_10_z_us r 5 6 h18)
    (cut6_7_z_10s r 5 h6)
    (cut10_0_z_up r 6 7)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_7_z_up r 6 10)
    (cut7_0_10_us r 7 h12)
    (cut7_5_10_us r 0 h8)
    (cut7_6_10_us r 5 h5)
    (cut7_10_z_us r 10 6 h17)

theorem seed23950 (r : Model) : Yes (asgn r) (seeds 23950) :=
  moveClause r 23950 (sparseMask 0x5101a6069b06be06e7076f078e0879097509c709d00b8130f330fb313b31bf3343334d3397340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6861 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h13)
    (cut0_6_8_5s r h9)
    (cut0_10_8_6s r h6)
    (cut0_8_z_10s r 8 h10)
    (cut5_0_z_8s r 0 h12)
    (cut5_6_z_us r 0 5 h15)
    (cut5_10_z_6s r 0 h8)
    (cut5_8_z_10s r 0 h7)
    (cut6_0_z_8s r 5 h11)
    (cut6_5_z_us r 5 0 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut6_8_z_10s r 5 h5)
    (cut10_0_z_up r 6 8)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_8_z_up r 6 10)
    (cut8_0_10_up r 8 h17)
    (cut8_5_10_up r 0 h18)
    (cut8_6_10_up r 5 h19)
    (cut8_10_z_up r 10 6 h20)

theorem seed23951 (r : Model) : Yes (asgn r) (seeds 23951) :=
  moveClause r 23951 (sparseMask 0x5b069b06e7076f090f097509c70b8130fd3105314531f33347334d339b340f3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6863 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTest r.q 0 5 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_9_us r 0 h13)
    (cut0_6_9_5s r h9)
    (cut0_10_9_6s r h6)
    (cut0_9_z_10s r 9 h10)
    (cut5_0_z_9s r 0 h12)
    (cut5_6_z_us r 0 5 h15)
    (cut5_10_z_6s r 0 h8)
    (cut5_9_z_10s r 0 h7)
    (cut6_0_z_9s r 5 h11)
    (cut6_5_z_us r 5 0 h16)
    (cut6_10_z_us r 5 6 h14)
    (cut6_9_z_10s r 5 h5)
    (cut10_0_z_up r 6 9)
    (cut10_5_z_up r 6 0)
    (cut10_6_z_up r 6 5)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)

theorem seed23952 (r : Model) : Yes (asgn r) (seeds 23952) :=
  moveClause r 23952 (sparseMask 0xa30145018f01eb02af0315038f03bd0625065506af07b1082d09d109e30b813087308d30eb30ed30ef3161316532513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq396 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 7 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 2 0 h17)
    (cut0_7_z_5s r 2 h11)
    (cut0_1_z_7s r 2 h13)
    (cut0_2_z_us r 2 1 h20)
    (cut5_0_z_us r 0 2 h23)
    (cut5_7_z_us r 0 5 h14)
    (cut5_1_z_7s r 0 h7)
    (cut5_2_z_us r 0 1 h19)
    (cut7_0_z_us r 5 2 h22)
    (cut7_5_z_us r 5 0 h15)
    (cut7_1_z_us r 5 7 h21)
    (cut7_2_z_us r 5 1 h18)
    (cut1_0_7_us r 2 h12)
    (cut1_5_7_us r 0 h8)
    (cut1_7_z_5s r 7 h10)
    (cut1_2_7_us r 1 h6)
    (cut2_0_z_us r 1 2 h24)
    (cut2_5_z_us r 1 0 h16)
    (cut2_7_z_5s r 1 h9)
    (cut2_1_z_7s r 1 h5)

theorem seed23953 (r : Model) : Yes (asgn r) (seeds 23953) :=
  moveClause r 23953 (sparseMask 0x1170145018f01eb02af052b059905c70625068506af07b1082d09fd0a0d0b813087308d30eb30ed3159315d3161316532b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6788 r) rfl
  let h6 := neg h (eq6622 r) rfl
  let h7 := neg h (eq6620 r) rfl
  let h8 := neg h (eq6618 r) rfl
  let h9 := neg h (eq6616 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 5 7 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h17)
    (cut0_7_z_5s r 4 h11)
    (cut0_1_z_7s r 4 h13)
    (cut0_4_z_us r 4 1 h20)
    (cut5_0_z_us r 0 4 h23)
    (cut5_7_z_us r 0 5 h14)
    (cut5_1_z_7s r 0 h6)
    (cut5_4_z_us r 0 1 h19)
    (cut7_0_z_us r 5 4 h22)
    (cut7_5_z_us r 5 0 h15)
    (cut7_1_z_us r 5 7 h21)
    (cut7_4_z_us r 5 1 h18)
    (cut1_0_7_us r 4 h12)
    (cut1_5_7_us r 0 h7)
    (cut1_7_z_5s r 7 h10)
    (cut1_4_7_us r 1 h9)
    (cut4_0_z_us r 1 4 h24)
    (cut4_5_z_us r 1 0 h16)
    (cut4_7_z_5s r 1 h5)
    (cut4_1_z_7s r 1 h8)

theorem seed23954 (r : Model) : Yes (asgn r) (seeds 23954) :=
  moveClause r 23954 (sparseMask 0x690145018f0201028102af02ff03bd0625063d06af07b1082d0a4f0a5f0b813089308f30eb30ed30ef3163316732513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 7 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h17)
    (cut0_7_z_5s r 1 h11)
    (cut0_2_z_7s r 1 h13)
    (cut0_1_z_us r 1 2 h21)
    (cut5_0_z_us r 0 1 h23)
    (cut5_7_z_us r 0 5 h14)
    (cut5_2_z_7s r 0 h7)
    (cut5_1_z_us r 0 2 h20)
    (cut7_0_z_us r 5 1 h22)
    (cut7_5_z_us r 5 0 h15)
    (cut7_2_z_us r 5 7 h18)
    (cut7_1_z_us r 5 2 h19)
    (cut2_0_7_us r 1 h12)
    (cut2_5_7_us r 0 h8)
    (cut2_7_z_5s r 7 h9)
    (cut2_1_7_us r 2 h5)
    (cut1_0_z_us r 2 1 h24)
    (cut1_5_z_us r 2 0 h16)
    (cut1_7_z_5s r 2 h10)
    (cut1_2_z_7s r 2 h6)

theorem seed23955 (r : Model) : Yes (asgn r) (seeds 23955) :=
  moveClause r 23955 (sparseMask 0x3d016d018f02ff03bd069b06af0703076f078107b1082d083d0a970b8130df30e730ef31633167316b316f334f339d339f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6907 r) rfl
  let h6 := neg h (eq6906 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 7 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_7_6_5s r h7)
    (cut0_2_6_7s r h6)
    (cut0_6_z_us r 6 2 h19)
    (cut5_0_z_6s r 0 h13)
    (cut5_7_z_us r 0 5 h16)
    (cut5_2_z_7s r 0 h10)
    (cut5_6_z_us r 0 2 h18)
    (cut7_0_z_us r 5 6 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_2_z_us r 5 7 h22)
    (cut7_6_z_us r 5 2 h17)
    (cut2_0_7_6s r h5)
    (cut2_5_7_us r 0 h11)
    (cut2_7_z_5s r 7 h12)
    (cut2_6_7_us r 2 h9)
    (cut6_0_z_us r 2 6 h24)
    (cut6_5_z_us r 2 0 h21)
    (cut6_7_z_us r 2 5 h15)
    (cut6_2_z_7s r 2 h8)

theorem seed23956 (r : Model) : Yes (asgn r) (seeds 23956) :=
  moveClause r 23956 (sparseMask 0x690145018f0201028102af040d04c50625063d06af07b1082d0a4f0ac30b81308b309130eb30ed3151315532353259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 7 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h17)
    (cut0_7_z_5s r 1 h11)
    (cut0_3_z_7s r 1 h13)
    (cut0_1_z_us r 1 3 h21)
    (cut5_0_z_us r 0 1 h23)
    (cut5_7_z_us r 0 5 h14)
    (cut5_3_z_7s r 0 h5)
    (cut5_1_z_us r 0 3 h20)
    (cut7_0_z_us r 5 1 h22)
    (cut7_5_z_us r 5 0 h15)
    (cut7_3_z_us r 5 7 h18)
    (cut7_1_z_us r 5 3 h19)
    (cut3_0_7_us r 1 h12)
    (cut3_5_7_us r 0 h6)
    (cut3_7_z_5s r 7 h7)
    (cut3_1_7_us r 3 h8)
    (cut1_0_z_us r 3 1 h24)
    (cut1_5_z_us r 3 0 h16)
    (cut1_7_z_5s r 3 h10)
    (cut1_3_z_7s r 3 h9)

theorem seed23957 (r : Model) : Yes (asgn r) (seeds 23957) :=
  moveClause r 23957 (sparseMask 0xdd0145018f0423049704c5051505c70625066d06af07b1082d09e90b410b8130bf30c130eb32353255325732b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h17)
    (cut0_7_z_5s r 3 h11)
    (cut0_4_z_7s r 3 h13)
    (cut0_3_z_us r 3 4 h21)
    (cut5_0_z_us r 0 3 h23)
    (cut5_7_z_us r 0 5 h14)
    (cut5_4_z_7s r 0 h5)
    (cut5_3_z_us r 0 4 h20)
    (cut7_0_z_us r 5 3 h22)
    (cut7_5_z_us r 5 0 h15)
    (cut7_4_z_us r 5 7 h18)
    (cut7_3_z_us r 5 4 h19)
    (cut4_0_7_us r 3 h12)
    (cut4_5_7_us r 0 h6)
    (cut4_7_z_5s r 7 h7)
    (cut4_3_7_us r 4 h8)
    (cut3_0_z_us r 4 3 h24)
    (cut3_5_z_us r 4 0 h16)
    (cut3_7_z_5s r 4 h10)
    (cut3_4_z_7s r 4 h9)

theorem seed23958 (r : Model) : Yes (asgn r) (seeds 23958) :=
  moveClause r 23958 (sparseMask 0x3d016d018f051505c7069b06af0703076f078107b1082d083d0b590b8130df30e732b132c532c732c932cb334f33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_7_6_5s r h7)
    (cut0_4_6_7s r h6)
    (cut0_6_z_us r 6 4 h19)
    (cut5_0_z_6s r 0 h13)
    (cut5_7_z_us r 0 5 h16)
    (cut5_4_z_7s r 0 h10)
    (cut5_6_z_us r 0 4 h18)
    (cut7_0_z_us r 5 6 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_4_z_us r 5 7 h22)
    (cut7_6_z_us r 5 4 h17)
    (cut4_0_7_6s r h5)
    (cut4_5_7_us r 0 h11)
    (cut4_7_z_5s r 7 h12)
    (cut4_6_7_us r 4 h9)
    (cut6_0_z_us r 4 6 h24)
    (cut6_5_z_us r 4 0 h21)
    (cut6_7_z_us r 4 5 h15)
    (cut6_4_z_7s r 4 h8)

theorem seed23959 (r : Model) : Yes (asgn r) (seeds 23959) :=
  moveClause r 23959 (sparseMask 0x5101ab051505c705db06af06c107b1082d084b087d08d508ef0b6b0b8130f330fb317932b132c532c732cd3355342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6870 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_7_8_5s r h7)
    (cut0_4_8_7s r h6)
    (cut0_8_z_us r 8 4 h17)
    (cut5_0_z_8s r 0 h13)
    (cut5_7_z_us r 0 5 h19)
    (cut5_4_z_7s r 0 h9)
    (cut5_8_z_us r 0 4 h16)
    (cut7_0_z_8s r 5 h12)
    (cut7_5_z_us r 5 0 h21)
    (cut7_4_z_us r 5 7 h23)
    (cut7_8_z_us r 5 4 h15)
    (cut4_0_7_8s r h5)
    (cut4_5_7_us r 0 h10)
    (cut4_7_z_5s r 7 h11)
    (cut4_8_7_us r 4 h8)
    (cut8_0_z_us r 4 8 h24)
    (cut8_5_z_us r 4 0 h20)
    (cut8_7_z_us r 4 5 h18)
    (cut8_4_z_us r 4 7 h22)

theorem seed23960 (r : Model) : Yes (asgn r) (seeds 23960) :=
  moveClause r 23960 (sparseMask 0x145018f01e502af062506af06ed078107b1082d083d0a4f0b81307b308130eb31213125312931313169316d3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h21)
    (cut0_7_z_5s r 1 h14)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h16)
    (cut5_0_z_us r 0 1 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_1_z_6s r 0 h12)
    (cut7_0_z_us r 5 1 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h22)
    (cut6_0_7_us r 1 h10)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_1_7_us r 6 h8)
    (cut1_0_6_us r 1 h15)
    (cut1_5_6_us r 0 h13)
    (cut1_7_6_5s r h5)
    (cut1_6_z_7s r 6 h9)

theorem seed23961 (r : Model) : Yes (asgn r) (seeds 23961) :=
  moveClause r 23961 (sparseMask 0x145018f02f903bd062506af06ed078107b1082d083d09d10b81307d308330eb3123312731293131316b316f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h21)
    (cut0_7_z_5s r 2 h14)
    (cut0_6_z_7s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut5_0_z_us r 0 2 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut7_0_z_us r 5 2 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_2_z_us r 5 6 h22)
    (cut6_0_7_us r 2 h10)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_2_7_us r 6 h8)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_7_6_5s r h5)
    (cut2_6_z_7s r 6 h9)

theorem seed23962 (r : Model) : Yes (asgn r) (seeds 23962) :=
  moveClause r 23962 (sparseMask 0x145018f040704c5062506af06ed078107b1082d083d09e90b81307f308530eb3129313132453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h21)
    (cut0_7_z_5s r 3 h14)
    (cut0_6_z_7s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut5_0_z_us r 0 3 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut7_0_z_us r 5 3 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_3_z_us r 5 6 h22)
    (cut6_0_7_us r 3 h12)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_3_7_us r 6 h8)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_7_6_5s r h5)
    (cut3_6_z_7s r 6 h9)

theorem seed23963 (r : Model) : Yes (asgn r) (seeds 23963) :=
  moveClause r 23963 (sparseMask 0x145018f050f05c7062506af06ed078107b1082d083d09fd0b8130bb30bd30eb3129313132b932bb32c932cb3351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h21)
    (cut0_7_z_5s r 4 h14)
    (cut0_6_z_7s r 4 h13)
    (cut0_4_z_6s r 4 h16)
    (cut5_0_z_us r 0 4 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_4_z_6s r 0 h10)
    (cut7_0_z_us r 5 4 h23)
    (cut7_5_z_us r 5 0 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_4_z_us r 5 6 h22)
    (cut6_0_7_us r 4 h12)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut6_4_7_us r 6 h8)
    (cut4_0_6_us r 4 h15)
    (cut4_5_6_us r 0 h11)
    (cut4_7_6_5s r h5)
    (cut4_6_z_7s r 6 h9)

theorem seed23964 (r : Model) : Yes (asgn r) (seeds 23964) :=
  moveClause r 23964 (sparseMask 0x5101ab06af06c106ed0781079107b1082d083d084b086908ef0b8130f330fb31353179334533513353335533df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6569 r) rfl
  let h15 := neg h (eq6565 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h15)
    (cut0_7_8_5s r h8)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut5_0_z_8s r 0 h14)
    (cut5_7_z_us r 0 5 h19)
    (cut5_6_z_7s r 0 h10)
    (cut5_8_z_6s r 0 h11)
    (cut7_0_z_8s r 5 h12)
    (cut7_5_z_us r 5 0 h23)
    (cut7_6_z_us r 5 7 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut6_0_7_8s r h5)
    (cut6_5_7_us r 0 h9)
    (cut6_7_z_us r 7 5 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_0_z_us r 6 8 h24)
    (cut8_5_z_us r 6 0 h22)
    (cut8_7_z_us r 6 5 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed23965 (r : Model) : Yes (asgn r) (seeds 23965) :=
  moveClause r 23965 (sparseMask 0x5b01c006af06d006ed0781079e07b1082d083d0856090109690b8130fd3105313f3183334933513353335933e334473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6872 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6574 r) rfl
  let h15 := neg h (eq6570 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h15)
    (cut0_7_9_5s r h8)
    (cut0_6_9_7s r h6)
    (cut0_9_z_6s r 9 h13)
    (cut5_0_z_9s r 0 h14)
    (cut5_7_z_us r 0 5 h18)
    (cut5_6_z_7s r 0 h10)
    (cut5_9_z_6s r 0 h11)
    (cut7_0_z_9s r 5 h12)
    (cut7_5_z_us r 5 0 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut6_0_7_9s r h5)
    (cut6_5_7_us r 0 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut6_9_7_us r 6 h7)
    (cut9_0_z_up r 6 9 h21)
    (cut9_5_z_up r 6 0 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut9_6_z_up r 6 7 h23)

theorem seed23966 (r : Model) : Yes (asgn r) (seeds 23966) :=
  moveClause r 23966 (sparseMask 0x145018f01ab01f102c3062506af06c107b1082d084b086d08ef0a4f0b813093309930eb31733175319f31a331b333573515) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7094 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6520 r) rfl
  let h14 := neg h (eq6517 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h20)
    (cut0_7_z_5s r 1 h12)
    (cut0_8_z_7s r 1 h11)
    (cut0_1_z_8s r 1 h14)
    (cut5_0_z_us r 0 1 h24)
    (cut5_7_z_us r 0 5 h17)
    (cut5_8_z_7s r 0 h6)
    (cut5_1_z_8s r 0 h8)
    (cut7_0_z_us r 5 1 h23)
    (cut7_5_z_us r 5 0 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut7_1_z_8s r 5 h7)
    (cut8_0_z_us r 7 1 h22)
    (cut8_5_z_us r 7 0 h18)
    (cut8_7_z_us r 7 5 h16)
    (cut8_1_z_us r 7 8 h21)
    (cut1_0_8_us r 1 h13)
    (cut1_5_8_us r 0 h9)
    (cut1_7_8_5s r h5)
    (cut1_8_z_7s r 8 h10)

theorem seed23967 (r : Model) : Yes (asgn r) (seeds 23967) :=
  moveClause r 23967 (sparseMask 0x145018f01ab041304d9062506af06c107b1082d084b086d08ef09e90b813097309d30eb31733261326f32713279335735b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6522 r) rfl
  let h14 := neg h (eq6519 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h20)
    (cut0_7_z_5s r 3 h12)
    (cut0_8_z_7s r 3 h11)
    (cut0_3_z_8s r 3 h14)
    (cut5_0_z_us r 0 3 h24)
    (cut5_7_z_us r 0 5 h17)
    (cut5_8_z_7s r 0 h6)
    (cut5_3_z_8s r 0 h8)
    (cut7_0_z_us r 5 3 h23)
    (cut7_5_z_us r 5 0 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut7_3_z_8s r 5 h7)
    (cut8_0_z_us r 7 3 h22)
    (cut8_5_z_us r 7 0 h18)
    (cut8_7_z_us r 7 5 h16)
    (cut8_3_z_us r 7 8 h21)
    (cut3_0_8_us r 3 h13)
    (cut3_5_8_us r 0 h9)
    (cut3_7_8_5s r h5)
    (cut3_8_z_7s r 8 h10)

theorem seed23968 (r : Model) : Yes (asgn r) (seeds 23968) :=
  moveClause r 23968 (sparseMask 0x145018f01ab051b05db062506af06c107b1082d084b086d08ef09fd0b8130c330c530eb317332cd32d332d532dd335735e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7196 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6802 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h20)
    (cut0_7_z_5s r 4 h12)
    (cut0_8_z_7s r 4 h11)
    (cut0_4_z_8s r 4 h14)
    (cut5_0_z_us r 0 4 h24)
    (cut5_7_z_us r 0 5 h17)
    (cut5_8_z_7s r 0 h6)
    (cut5_4_z_8s r 0 h8)
    (cut7_0_z_us r 5 4 h23)
    (cut7_5_z_us r 5 0 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut7_4_z_8s r 5 h7)
    (cut8_0_z_us r 7 4 h22)
    (cut8_5_z_us r 7 0 h18)
    (cut8_7_z_us r 7 5 h16)
    (cut8_4_z_us r 7 8 h21)
    (cut4_0_8_us r 4 h13)
    (cut4_5_8_us r 0 h9)
    (cut4_7_8_5s r h5)
    (cut4_8_z_7s r 8 h10)

theorem seed23969 (r : Model) : Yes (asgn r) (seeds 23969) :=
  moveClause r 23969 (sparseMask 0x3d018f01ab06af06c106f3079107b1082d084b086d08ef0b8130df30e73133313b334f33573363336533df33e933eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_7_6_5s r h12)
    (cut0_8_6_7s r h7)
    (cut0_6_z_8s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_7_z_us r 0 5 h19)
    (cut5_8_z_7s r 0 h11)
    (cut5_6_z_8s r 0 h10)
    (cut7_0_z_us r 5 6 h24)
    (cut7_5_z_us r 5 0 h22)
    (cut7_8_z_us r 5 7 h17)
    (cut7_6_z_8s r 5 h5)
    (cut8_0_z_us r 7 6 h23)
    (cut8_5_z_us r 7 0 h21)
    (cut8_7_z_us r 7 5 h18)
    (cut8_6_z_us r 7 8 h20)
    (cut6_0_8_us r 6 h13)
    (cut6_5_8_us r 0 h9)
    (cut6_7_8_us r 5 h6)
    (cut6_8_z_7s r 8 h8)

theorem seed23970 (r : Model) : Yes (asgn r) (seeds 23970) :=
  moveClause r 23970 (sparseMask 0x6501a606af06c107b1082d084b086d08ef097d09cc09d00b813107310f318d31c13357335d33733451) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6874 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h12)
    (cut0_7_10_5s r h7)
    (cut0_8_10_7s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut5_0_z_10s r 0 h11)
    (cut5_7_z_us r 0 5 h15)
    (cut5_8_z_7s r 0 h8)
    (cut5_10_z_8s r 0 h6)
    (cut7_0_z_10s r 5 h10)
    (cut7_5_z_us r 5 0 h17)
    (cut7_8_z_us r 5 7 h13)
    (cut7_10_z_8p r 5 h19)
    (cut8_0_z_10p r 7 h18)
    (cut8_5_z_us r 7 0 h16)
    (cut8_7_z_us r 7 5 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)

theorem seed23971 (r : Model) : Yes (asgn r) (seeds 23971) :=
  moveClause r 23971 (sparseMask 0x145018f01c0030b03e2062506af06d007b1082d08560905096909d10b8130a130a730eb317d318131d931dd31ed335b357d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7146 r) rfl
  let h6 := neg h (eq6873 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h18)
    (cut0_7_z_5s r 2 h12)
    (cut0_9_z_7s r 2 h11)
    (cut0_2_z_9s r 2 h14)
    (cut5_0_z_us r 0 2 h20)
    (cut5_7_z_us r 0 5 h16)
    (cut5_9_z_7s r 0 h6)
    (cut5_2_z_9s r 0 h8)
    (cut7_0_z_us r 5 2 h19)
    (cut7_5_z_us r 5 0 h17)
    (cut7_9_z_us r 5 7 h15)
    (cut7_2_z_9s r 5 h7)
    (cut9_0_z_up r 7 2 h21)
    (cut9_5_z_up r 7 0 h23)
    (cut9_7_z_up r 7 5 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut2_0_9_us r 2 h13)
    (cut2_5_9_us r 0 h9)
    (cut2_7_9_5s r h5)
    (cut2_9_z_7s r 9 h10)

theorem seed23972 (r : Model) : Yes (asgn r) (seeds 23972) :=
  moveClause r 23972 (sparseMask 0x3d018f01c006af06d006f9079e07b1082d0856090509690b8130df30e7313d3145334f335b3377337933e333f733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_7_6_5s r h12)
    (cut0_9_6_7s r h7)
    (cut0_6_z_9s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_7_z_us r 0 5 h18)
    (cut5_9_z_7s r 0 h11)
    (cut5_6_z_9s r 0 h10)
    (cut7_0_z_us r 5 6 h20)
    (cut7_5_z_us r 5 0 h19)
    (cut7_9_z_us r 5 7 h17)
    (cut7_6_z_9s r 5 h5)
    (cut9_0_z_up r 7 6 h21)
    (cut9_5_z_up r 7 0 h22)
    (cut9_7_z_up r 7 5 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut6_0_9_us r 6 h13)
    (cut6_5_9_us r 0 h9)
    (cut6_7_9_us r 5 h6)
    (cut6_9_z_7s r 9 h8)

theorem seed23973 (r : Model) : Yes (asgn r) (seeds 23973) :=
  moveClause r 23973 (sparseMask 0x5101aa01c006af06c006d007b1082d084a0856087308ee08f609050969096e0b8130f330fb317931b73355335b33833453) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h12)
    (cut0_7_8_5s r h8)
    (cut0_9_8_7s r h5)
    (cut0_8_z_9s r 8 h9)
    (cut5_0_z_8s r 0 h11)
    (cut5_7_z_us r 0 5 h14)
    (cut5_9_z_7s r 0 h7)
    (cut5_8_z_9s r 0 h6)
    (cut7_0_z_8s r 5 h10)
    (cut7_5_z_us r 5 0 h15)
    (cut7_9_z_us r 5 7 h13)
    (cut7_8_z_9p r 5 h22)
    (cut9_0_z_up r 7 8 h17)
    (cut9_5_z_up r 7 0 h19)
    (cut9_7_z_up r 7 5 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_5_9_up r 0 h18)
    (cut8_7_9_up r 5 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed23974 (r : Model) : Yes (asgn r) (seeds 23974) :=
  moveClause r 23974 (sparseMask 0x6506af06d007b1082d085609050969098109ca0b813107310f318d31f5335b335d33873455) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6874 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 5 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h12)
    (cut0_7_10_5s r h7)
    (cut0_9_10_7s r h5)
    (cut0_10_z_9s r 10 h9)
    (cut5_0_z_10s r 0 h11)
    (cut5_7_z_us r 0 5 h14)
    (cut5_9_z_7s r 0 h8)
    (cut5_10_z_9s r 0 h6)
    (cut7_0_z_10s r 5 h10)
    (cut7_5_z_us r 5 0 h15)
    (cut7_9_z_us r 5 7 h13)
    (cut7_10_z_9p r 5 h18)
    (cut9_0_z_10p r 7)
    (cut9_5_z_up r 7 0 h16)
    (cut9_7_z_up r 7 5 h17)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_5_z_up r 9 0)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)

theorem seed23975 (r : Model) : Yes (asgn r) (seeds 23975) :=
  moveClause r 23975 (sparseMask 0x145018f01fd062506af07b1082d097909cd0a4f0b8130ab30b130eb31873189320b320f321f335f353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h18)
    (cut0_7_z_5s r 1 h12)
    (cut0_10_z_7s r 1 h11)
    (cut0_1_z_10s r 1 h14)
    (cut5_0_z_us r 0 1 h20)
    (cut5_7_z_us r 0 5 h16)
    (cut5_10_z_7s r 0 h6)
    (cut5_1_z_10s r 0 h8)
    (cut7_0_z_us r 5 1 h19)
    (cut7_5_z_us r 5 0 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut7_1_z_10s r 5 h7)
    (cut10_0_z_up r 7 1)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_1_z_up r 7 10)
    (cut1_0_10_us r 1 h13)
    (cut1_5_10_us r 0 h9)
    (cut1_7_10_5s r h5)
    (cut1_10_z_7s r 10 h10)

theorem seed23976 (r : Model) : Yes (asgn r) (seeds 23976) :=
  moveClause r 23976 (sparseMask 0x145018f0311062506af07b1082d097909cd09d10b8130ad30b330eb3187318b320d32113221335f358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h18)
    (cut0_7_z_5s r 2 h12)
    (cut0_10_z_7s r 2 h11)
    (cut0_2_z_10s r 2 h14)
    (cut5_0_z_us r 0 2 h20)
    (cut5_7_z_us r 0 5 h16)
    (cut5_10_z_7s r 0 h6)
    (cut5_2_z_10s r 0 h8)
    (cut7_0_z_us r 5 2 h19)
    (cut7_5_z_us r 5 0 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut7_2_z_10s r 5 h7)
    (cut10_0_z_up r 7 2)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_2_z_up r 7 10)
    (cut2_0_10_us r 2 h13)
    (cut2_5_10_us r 0 h9)
    (cut2_7_10_5s r h5)
    (cut2_10_z_7s r 10 h10)

theorem seed23977 (r : Model) : Yes (asgn r) (seeds 23977) :=
  moveClause r 23977 (sparseMask 0x145018f041f062506af07b1082d097909cd09e90b8130af30b530eb31873265329f32a132a9335f35c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7184 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h18)
    (cut0_7_z_5s r 3 h12)
    (cut0_10_z_7s r 3 h11)
    (cut0_3_z_10s r 3 h14)
    (cut5_0_z_us r 0 3 h20)
    (cut5_7_z_us r 0 5 h16)
    (cut5_10_z_7s r 0 h6)
    (cut5_3_z_10s r 0 h8)
    (cut7_0_z_us r 5 3 h19)
    (cut7_5_z_us r 5 0 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut7_3_z_10s r 5 h7)
    (cut10_0_z_up r 7 3)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_3_z_up r 7 10)
    (cut3_0_10_us r 3 h13)
    (cut3_5_10_us r 0 h9)
    (cut3_7_10_5s r h5)
    (cut3_10_z_7s r 10 h10)

theorem seed23978 (r : Model) : Yes (asgn r) (seeds 23978) :=
  moveClause r 23978 (sparseMask 0x3d018f06af06ff07b1082d097909cd0b8130df30e73147314f334f335f338b338d33e7340534073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h16)
    (cut0_7_6_5s r h12)
    (cut0_10_6_7s r h7)
    (cut0_6_z_10s r 6 h14)
    (cut5_0_z_6s r 0 h15)
    (cut5_7_z_us r 0 5 h18)
    (cut5_10_z_7s r 0 h11)
    (cut5_6_z_10s r 0 h10)
    (cut7_0_z_us r 5 6 h20)
    (cut7_5_z_us r 5 0 h19)
    (cut7_10_z_us r 5 7 h17)
    (cut7_6_z_10s r 5 h5)
    (cut10_0_z_up r 7 6)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h13)
    (cut6_5_10_us r 0 h9)
    (cut6_7_10_us r 5 h6)
    (cut6_10_z_7s r 10 h8)

theorem seed23979 (r : Model) : Yes (asgn r) (seeds 23979) :=
  moveClause r 23979 (sparseMask 0x5101a606af06be07b1082d0848087908ec097909cd09d00b8130f330fb317931bf3355335f33973457) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h12)
    (cut0_7_8_5s r h8)
    (cut0_10_8_7s r h5)
    (cut0_8_z_10s r 8 h9)
    (cut5_0_z_8s r 0 h11)
    (cut5_7_z_us r 0 5 h14)
    (cut5_10_z_7s r 0 h7)
    (cut5_8_z_10s r 0 h6)
    (cut7_0_z_8s r 5 h10)
    (cut7_5_z_us r 5 0 h15)
    (cut7_10_z_us r 5 7 h13)
    (cut7_8_z_10p r 5 h19)
    (cut10_0_z_up r 7 8)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h16)
    (cut8_5_10_up r 0 h17)
    (cut8_7_10_up r 5 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed23980 (r : Model) : Yes (asgn r) (seeds 23980) :=
  moveClause r 23980 (sparseMask 0x5b06af07b1082d090f0966097909cd0b8130fd3105318331f33359335f339b3459) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6872 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 0 5 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_9_us r 0 h12)
    (cut0_7_9_5s r h8)
    (cut0_10_9_7s r h5)
    (cut0_9_z_10s r 9 h9)
    (cut5_0_z_9s r 0 h11)
    (cut5_7_z_us r 0 5 h14)
    (cut5_10_z_7s r 0 h7)
    (cut5_9_z_10s r 0 h6)
    (cut7_0_z_9s r 5 h10)
    (cut7_5_z_us r 5 0 h15)
    (cut7_10_z_us r 5 7 h13)
    (cut7_9_z_10p r 5 h16)
    (cut10_0_z_up r 7 9)
    (cut10_5_z_up r 7 0)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)

theorem seed23981 (r : Model) : Yes (asgn r) (seeds 23981) :=
  moveClause r 23981 (sparseMask 0xdd014501ab01f102c30423049704d90625066d06c1086508d509e909f90b813093309930f530f7318f3193319f31a33237) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6727 r) rfl
  let h6 := neg h (eq6653 r) rfl
  let h7 := neg h (eq6651 r) rfl
  let h8 := neg h (eq6645 r) rfl
  let h9 := neg h (eq6643 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 8 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 3 0 h17)
    (cut0_8_z_5s r 3 h11)
    (cut0_1_z_8s r 3 h13)
    (cut0_3_z_us r 3 1 h20)
    (cut5_0_z_us r 0 3 h23)
    (cut5_8_z_us r 0 5 h14)
    (cut5_1_z_8s r 0 h6)
    (cut5_3_z_us r 0 1 h19)
    (cut8_0_z_us r 5 3 h22)
    (cut8_5_z_us r 5 0 h15)
    (cut8_1_z_us r 5 8 h21)
    (cut8_3_z_us r 5 1 h18)
    (cut1_0_8_us r 3 h12)
    (cut1_5_8_us r 0 h7)
    (cut1_8_z_5s r 8 h10)
    (cut1_3_8_us r 1 h9)
    (cut3_0_z_us r 1 3 h24)
    (cut3_5_z_us r 1 0 h16)
    (cut3_8_z_5s r 1 h5)
    (cut3_1_z_8s r 1 h8)

theorem seed23982 (r : Model) : Yes (asgn r) (seeds 23982) :=
  moveClause r 23982 (sparseMask 0x117014501ab01f102c3052b059905db0625068506c1086508d509fd0a0d0b813093309930f530f73197319b319f31a332b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6789 r) rfl
  let h6 := neg h (eq6653 r) rfl
  let h7 := neg h (eq6651 r) rfl
  let h8 := neg h (eq6649 r) rfl
  let h9 := neg h (eq6647 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq663 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 5 8 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h17)
    (cut0_8_z_5s r 4 h11)
    (cut0_1_z_8s r 4 h13)
    (cut0_4_z_us r 4 1 h20)
    (cut5_0_z_us r 0 4 h23)
    (cut5_8_z_us r 0 5 h14)
    (cut5_1_z_8s r 0 h6)
    (cut5_4_z_us r 0 1 h19)
    (cut8_0_z_us r 5 4 h22)
    (cut8_5_z_us r 5 0 h15)
    (cut8_1_z_us r 5 8 h21)
    (cut8_4_z_us r 5 1 h18)
    (cut1_0_8_us r 4 h12)
    (cut1_5_8_us r 0 h7)
    (cut1_8_z_5s r 8 h10)
    (cut1_4_8_us r 1 h9)
    (cut4_0_z_us r 1 4 h24)
    (cut4_5_z_us r 1 0 h16)
    (cut4_8_z_5s r 1 h5)
    (cut4_1_z_8s r 1 h8)

theorem seed23983 (r : Model) : Yes (asgn r) (seeds 23983) :=
  moveClause r 23983 (sparseMask 0x69014501ab0201028102c3030503d10625063d06c1086508d50a4f0a5f0b813095309b30f530f730f931a131a532673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq355 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 8 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h17)
    (cut0_8_z_5s r 1 h11)
    (cut0_2_z_8s r 1 h13)
    (cut0_1_z_us r 1 2 h21)
    (cut5_0_z_us r 0 1 h23)
    (cut5_8_z_us r 0 5 h14)
    (cut5_2_z_8s r 0 h7)
    (cut5_1_z_us r 0 2 h20)
    (cut8_0_z_us r 5 1 h22)
    (cut8_5_z_us r 5 0 h15)
    (cut8_2_z_us r 5 8 h18)
    (cut8_1_z_us r 5 2 h19)
    (cut2_0_8_us r 1 h12)
    (cut2_5_8_us r 0 h8)
    (cut2_8_z_5s r 8 h9)
    (cut2_1_8_us r 2 h5)
    (cut1_0_z_us r 2 1 h24)
    (cut1_5_z_us r 2 0 h16)
    (cut1_8_z_5s r 2 h10)
    (cut1_2_z_8s r 2 h6)

theorem seed23984 (r : Model) : Yes (asgn r) (seeds 23984) :=
  moveClause r 23984 (sparseMask 0xa3014501ab0315038f03d1041304d90625065506c1086508d509d10ad10b813097309d30f530f9319131953237326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq490 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h17)
    (cut0_8_z_5s r 2 h11)
    (cut0_3_z_8s r 2 h13)
    (cut0_2_z_us r 2 3 h21)
    (cut5_0_z_us r 0 2 h23)
    (cut5_8_z_us r 0 5 h14)
    (cut5_3_z_8s r 0 h5)
    (cut5_2_z_us r 0 3 h20)
    (cut8_0_z_us r 5 2 h22)
    (cut8_5_z_us r 5 0 h15)
    (cut8_3_z_us r 5 8 h18)
    (cut8_2_z_us r 5 3 h19)
    (cut3_0_8_us r 2 h12)
    (cut3_5_8_us r 0 h6)
    (cut3_8_z_5s r 8 h7)
    (cut3_2_8_us r 3 h8)
    (cut2_0_z_us r 3 2 h24)
    (cut2_5_z_us r 3 0 h16)
    (cut2_8_z_5s r 3 h10)
    (cut2_3_z_8s r 3 h9)

theorem seed23985 (r : Model) : Yes (asgn r) (seeds 23985) :=
  moveClause r 23985 (sparseMask 0x47018f01ab041304d906af06c107cb082d084b086508d508ef0b030b8130e930f13237326f3271327732793367341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h14)
    (cut0_8_7_5s r h7)
    (cut0_3_7_8s r h6)
    (cut0_7_z_us r 7 3 h19)
    (cut5_0_z_7s r 0 h13)
    (cut5_8_z_us r 0 5 h16)
    (cut5_3_z_8s r 0 h10)
    (cut5_7_z_us r 0 3 h18)
    (cut8_0_z_us r 5 7 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut8_7_z_us r 5 3 h17)
    (cut3_0_8_7s r h5)
    (cut3_5_8_us r 0 h11)
    (cut3_8_z_5s r 8 h12)
    (cut3_7_8_us r 3 h9)
    (cut7_0_z_us r 3 7 h24)
    (cut7_5_z_us r 3 0 h21)
    (cut7_8_z_us r 3 5 h15)
    (cut7_3_z_8s r 3 h8)

theorem seed23986 (r : Model) : Yes (asgn r) (seeds 23986) :=
  moveClause r 23986 (sparseMask 0xdd014501ab0423049704d9051b05db0625066d06c1086508d509e90b410b8130c330c530f53237326b326d32b332d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq788 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq164 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h17)
    (cut0_8_z_5s r 3 h11)
    (cut0_4_z_8s r 3 h13)
    (cut0_3_z_us r 3 4 h21)
    (cut5_0_z_us r 0 3 h23)
    (cut5_8_z_us r 0 5 h14)
    (cut5_4_z_8s r 0 h5)
    (cut5_3_z_us r 0 4 h20)
    (cut8_0_z_us r 5 3 h22)
    (cut8_5_z_us r 5 0 h15)
    (cut8_4_z_us r 5 8 h18)
    (cut8_3_z_us r 5 4 h19)
    (cut4_0_8_us r 3 h12)
    (cut4_5_8_us r 0 h6)
    (cut4_8_z_5s r 8 h7)
    (cut4_3_8_us r 4 h8)
    (cut3_0_z_us r 4 3 h24)
    (cut3_5_z_us r 4 0 h16)
    (cut3_8_z_5s r 4 h10)
    (cut3_4_z_8s r 4 h9)

theorem seed23987 (r : Model) : Yes (asgn r) (seeds 23987) :=
  moveClause r 23987 (sparseMask 0x3d016d01ab051b05db069b06c10703076f0791086508d508e30b590b8130df30e732b332d332d532d732d9336133c133c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6925 r) rfl
  let h6 := neg h (eq6924 r) rfl
  let h7 := neg h (eq6876 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_8_6_5s r h7)
    (cut0_4_6_8s r h6)
    (cut0_6_z_us r 6 4 h19)
    (cut5_0_z_6s r 0 h13)
    (cut5_8_z_us r 0 5 h16)
    (cut5_4_z_8s r 0 h10)
    (cut5_6_z_us r 0 4 h18)
    (cut8_0_z_us r 5 6 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut8_6_z_us r 5 4 h17)
    (cut4_0_8_6s r h5)
    (cut4_5_8_us r 0 h11)
    (cut4_8_z_5s r 8 h12)
    (cut4_6_8_us r 4 h9)
    (cut6_0_z_us r 4 6 h24)
    (cut6_5_z_us r 4 0 h21)
    (cut6_8_z_us r 4 5 h15)
    (cut6_4_z_8s r 4 h8)

theorem seed23988 (r : Model) : Yes (asgn r) (seeds 23988) :=
  moveClause r 23988 (sparseMask 0x47018f01ab051b05db06af06c107cb082d084b086508d508ef0b630b8130e930f132b332d332d532db32dd3367342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6879 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h14)
    (cut0_8_7_5s r h7)
    (cut0_4_7_8s r h6)
    (cut0_7_z_us r 7 4 h19)
    (cut5_0_z_7s r 0 h13)
    (cut5_8_z_us r 0 5 h16)
    (cut5_4_z_8s r 0 h10)
    (cut5_7_z_us r 0 4 h18)
    (cut8_0_z_us r 5 7 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut8_7_z_us r 5 4 h17)
    (cut4_0_8_7s r h5)
    (cut4_5_8_us r 0 h11)
    (cut4_8_z_5s r 8 h12)
    (cut4_7_8_us r 4 h9)
    (cut7_0_z_us r 4 7 h24)
    (cut7_5_z_us r 4 0 h21)
    (cut7_8_z_us r 4 5 h15)
    (cut7_4_z_8s r 4 h8)

theorem seed23989 (r : Model) : Yes (asgn r) (seeds 23989) :=
  moveClause r 23989 (sparseMask 0x5b01aa01c0051b05db05ec06c106d0086508d508f609130957096e0b710b8130fd310532b332d332d532df336d346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6882 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h13)
    (cut0_8_9_5s r h7)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h15)
    (cut5_0_z_9s r 0 h12)
    (cut5_8_z_us r 0 5 h16)
    (cut5_4_z_8s r 0 h9)
    (cut5_9_z_us r 0 4 h14)
    (cut8_0_z_9p r 5 h19)
    (cut8_5_z_us r 5 0 h17)
    (cut8_4_z_us r 5 8 h18)
    (cut8_9_z_up r 5 4 h24)
    (cut4_0_8_9s r h5)
    (cut4_5_8_us r 0 h10)
    (cut4_8_z_5s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_0_z_up r 4 9 h20)
    (cut9_5_z_up r 4 0 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed23990 (r : Model) : Yes (asgn r) (seeds 23990) :=
  moveClause r 23990 (sparseMask 0x6501a6051b05db06c1086508d5098509bf09d00b750b813107310f32b332d332d532e13371346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h13)
    (cut0_8_10_5s r h7)
    (cut0_4_10_8s r h6)
    (cut0_10_z_us r 10 4 h15)
    (cut5_0_z_10s r 0 h12)
    (cut5_8_z_us r 0 5 h16)
    (cut5_4_z_8s r 0 h9)
    (cut5_10_z_us r 0 4 h14)
    (cut8_0_z_10p r 5 h19)
    (cut8_5_z_us r 5 0 h17)
    (cut8_4_z_us r 5 8 h18)
    (cut8_10_z_up r 5 4 h20)
    (cut4_0_8_10s r h5)
    (cut4_5_8_us r 0 h10)
    (cut4_8_z_5s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_0_z_up r 4 10)
    (cut10_5_z_up r 4 0)
    (cut10_8_z_up r 4 5)
    (cut10_4_z_up r 4 8)

theorem seed23991 (r : Model) : Yes (asgn r) (seeds 23991) :=
  moveClause r 23991 (sparseMask 0x14501ab01e502c3062506c106f30791086508d508e30a4f0b81307b308130f5312131253133313b31a731ab3363336534ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7074 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h21)
    (cut0_8_z_5s r 1 h14)
    (cut0_6_z_8s r 1 h11)
    (cut0_1_z_6s r 1 h16)
    (cut5_0_z_us r 0 1 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_6_z_8s r 0 h7)
    (cut5_1_z_6s r 0 h12)
    (cut8_0_z_us r 5 1 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut8_1_z_us r 5 6 h22)
    (cut6_0_8_us r 1 h10)
    (cut6_5_8_us r 0 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut6_1_8_us r 6 h8)
    (cut1_0_6_us r 1 h15)
    (cut1_5_6_us r 0 h13)
    (cut1_8_6_5s r h5)
    (cut1_6_z_8s r 6 h9)

theorem seed23992 (r : Model) : Yes (asgn r) (seeds 23992) :=
  moveClause r 23992 (sparseMask 0x14501ab02f903d1062506c106f30791086508d508e309d10b81307d308330f5312331273133313b31a931ad33633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7122 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h21)
    (cut0_8_z_5s r 2 h14)
    (cut0_6_z_8s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut5_0_z_us r 0 2 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_6_z_8s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut8_0_z_us r 5 2 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut8_2_z_us r 5 6 h22)
    (cut6_0_8_us r 2 h10)
    (cut6_5_8_us r 0 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut6_2_8_us r 6 h8)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_8_6_5s r h5)
    (cut2_6_z_8s r 6 h9)

theorem seed23993 (r : Model) : Yes (asgn r) (seeds 23993) :=
  moveClause r 23993 (sparseMask 0x14501ab040704d9062506c106f30791086508d508e309e90b81307f308530f53133313b3245324732733275336333653599) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7160 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h21)
    (cut0_8_z_5s r 3 h14)
    (cut0_6_z_8s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut5_0_z_us r 0 3 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_6_z_8s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut8_0_z_us r 5 3 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut8_3_z_us r 5 6 h22)
    (cut6_0_8_us r 3 h12)
    (cut6_5_8_us r 0 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut6_3_8_us r 6 h8)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_8_6_5s r h5)
    (cut3_6_z_8s r 6 h9)

theorem seed23994 (r : Model) : Yes (asgn r) (seeds 23994) :=
  moveClause r 23994 (sparseMask 0x14501ab050f05db062506c106f30791086508d508e309fd0b8130bb30bd30f53133313b32b932bb32d732d93363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6538 r) rfl
  let h16 := neg h (eq6537 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h21)
    (cut0_8_z_5s r 4 h14)
    (cut0_6_z_8s r 4 h13)
    (cut0_4_z_6s r 4 h16)
    (cut5_0_z_us r 0 4 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_6_z_8s r 0 h7)
    (cut5_4_z_6s r 0 h10)
    (cut8_0_z_us r 5 4 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut8_4_z_us r 5 6 h22)
    (cut6_0_8_us r 4 h12)
    (cut6_5_8_us r 0 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut6_4_8_us r 6 h8)
    (cut4_0_6_us r 4 h15)
    (cut4_5_6_us r 0 h11)
    (cut4_8_6_5s r h5)
    (cut4_6_z_8s r 6 h9)

theorem seed23995 (r : Model) : Yes (asgn r) (seeds 23995) :=
  moveClause r 23995 (sparseMask 0x47018f01ab06af06c106f3079107b5084b086508d508e308ef0b8130e930f1312b334133633365336733eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6879 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6564 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h15)
    (cut0_8_7_5s r h9)
    (cut0_6_7_8s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut5_0_z_7s r 0 h14)
    (cut5_8_z_us r 0 5 h18)
    (cut5_6_z_8s r 0 h11)
    (cut5_7_z_6s r 0 h12)
    (cut8_0_z_us r 5 7 h23)
    (cut8_5_z_us r 5 0 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut8_7_z_us r 5 6 h19)
    (cut6_0_8_7s r h5)
    (cut6_5_8_us r 0 h10)
    (cut6_8_z_us r 8 5 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_0_z_us r 6 7 h24)
    (cut7_5_z_us r 6 0 h22)
    (cut7_8_z_us r 6 5 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed23996 (r : Model) : Yes (asgn r) (seeds 23996) :=
  moveClause r 23996 (sparseMask 0x5b01aa01c006c106d006f30791079e086508d508e308f60901096e0b8130fd3105313f334933633365336d33f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h14)
    (cut0_8_9_5s r h8)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut5_0_z_9s r 0 h13)
    (cut5_8_z_us r 0 5 h16)
    (cut5_6_z_8s r 0 h10)
    (cut5_9_z_6s r 0 h11)
    (cut8_0_z_9p r 5 h19)
    (cut8_5_z_us r 5 0 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_9_z_up r 5 6 h24)
    (cut6_0_8_9s r h5)
    (cut6_5_8_us r 0 h9)
    (cut6_8_z_us r 8 5 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_0_z_up r 6 9 h20)
    (cut9_5_z_up r 6 0 h21)
    (cut9_8_z_up r 6 5 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed23997 (r : Model) : Yes (asgn r) (seeds 23997) :=
  moveClause r 23997 (sparseMask 0x14501ab01eb02c3062506c107bb084b086508d508ef0a4f0b813087308d30f5316131653171317931af31b33369336b3501) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7084 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h21)
    (cut0_8_z_5s r 1 h14)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut5_0_z_us r 0 1 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_1_z_7s r 0 h12)
    (cut8_0_z_us r 5 1 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut8_1_z_us r 5 7 h22)
    (cut7_0_8_us r 1 h10)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut7_1_8_us r 7 h8)
    (cut1_0_7_us r 1 h15)
    (cut1_5_7_us r 0 h13)
    (cut1_8_7_5s r h5)
    (cut1_7_z_8s r 7 h9)

theorem seed23998 (r : Model) : Yes (asgn r) (seeds 23998) :=
  moveClause r 23998 (sparseMask 0x14501ab02ff03d1062506c107bb084b086508d508ef09d10b813089308f30f5316331673171317931b131b53369336b355d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7130 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h21)
    (cut0_8_z_5s r 2 h14)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut5_0_z_us r 0 2 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_2_z_7s r 0 h12)
    (cut8_0_z_us r 5 2 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut8_2_z_us r 5 7 h22)
    (cut7_0_8_us r 2 h10)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut7_2_8_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_5_7_us r 0 h13)
    (cut2_8_7_5s r h5)
    (cut2_7_z_8s r 7 h9)

theorem seed23999 (r : Model) : Yes (asgn r) (seeds 23999) :=
  moveClause r 23999 (sparseMask 0x14501ab040d04d9062506c107bb084b086508d508ef09e90b81308b309130f5317131793259325b327732793369336b35a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7166 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h21)
    (cut0_8_z_5s r 3 h14)
    (cut0_7_z_8s r 3 h13)
    (cut0_3_z_7s r 3 h16)
    (cut5_0_z_us r 0 3 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_3_z_7s r 0 h10)
    (cut8_0_z_us r 5 3 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut8_3_z_us r 5 7 h22)
    (cut7_0_8_us r 3 h12)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut7_3_8_us r 7 h8)
    (cut3_0_7_us r 3 h15)
    (cut3_5_7_us r 0 h11)
    (cut3_8_7_5s r h5)
    (cut3_7_z_8s r 7 h9)

end ElevenFiveSAT
