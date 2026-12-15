import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut1_7_5_8p (r : Model) (b0 : ¬q1005 r) (b1 : ¬q1007 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 5 8 :=
  cut r 1 7 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_10_5_8p (r : Model) (b0 : ¬q1222 r) (b1 : ¬q1223 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 5 8 :=
  cut r 1 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_6_5_9p (r : Model) (b0 : ¬q906 r) (b1 : ¬q907 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 5 9 :=
  cut r 1 6 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_5_10p (r : Model) (b0 : ¬q906 r) (b1 : ¬q907 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 5 10 :=
  cut r 1 6 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_5_10p (r : Model) (b0 : ¬q1005 r) (b1 : ¬q1006 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 5 10 :=
  cut r 1 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_5_10p (r : Model) (b0 : ¬q1093 r) (b1 : ¬q1094 r) (b2 : ¬q1095 r) : ¬Clash r.a r.g r.d 1 8 5 10 :=
  cut r 1 8 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_5_6p (r : Model) (b0 : ¬q1103 r) (b1 : ¬q1104 r) (b2 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 5 6 :=
  cut r 2 8 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_7p (r : Model) (b0 : ¬q918 r) (b1 : ¬q919 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 5 7 :=
  cut r 2 6 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_8p (r : Model) (b0 : ¬q917 r) (b1 : ¬q919 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 5 8 :=
  cut r 2 6 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_9p (r : Model) (b0 : ¬q917 r) (b1 : ¬q918 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 5 9 :=
  cut r 2 6 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_10p (r : Model) (b0 : ¬q917 r) (b1 : ¬q918 r) (b2 : ¬q919 r) : ¬Clash r.a r.g r.d 2 6 5 10 :=
  cut r 2 6 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_5_10p (r : Model) (b0 : ¬q1173 r) (b1 : ¬q1174 r) (b2 : ¬q1175 r) : ¬Clash r.a r.g r.d 2 9 5 10 :=
  cut r 2 9 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_5_9p (r : Model) (b0 : ¬q928 r) (b1 : ¬q929 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 5 9 :=
  cut r 3 6 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_7_6p (r : Model) (b0 : ¬q159 r) (b1 : ¬q161 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 7 6 :=
  cut r 5 0 7 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_6_7p (r : Model) (b0 : ¬q781 r) (b1 : ¬q784 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 6 7 :=
  cut r 0 5 6 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_8_6p (r : Model) (b0 : ¬q157 r) (b1 : ¬q161 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 8 6 :=
  cut r 5 0 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_6_8p (r : Model) (b0 : ¬q778 r) (b1 : ¬q784 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 6 8 :=
  cut r 0 5 6 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_6p (r : Model) (b0 : ¬q715 r) (b1 : ¬q716 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 7 6 :=
  cut r 5 4 7 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_6_7p (r : Model) (b0 : ¬q833 r) (b1 : ¬q834 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 6 7 :=
  cut r 4 5 6 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_8_6p (r : Model) (b0 : ¬q714 r) (b1 : ¬q716 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 8 6 :=
  cut r 5 4 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_6_8p (r : Model) (b0 : ¬q832 r) (b1 : ¬q834 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 6 8 :=
  cut r 4 5 6 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_6p (r : Model) (b0 : ¬q714 r) (b1 : ¬q715 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 9 6 :=
  cut r 5 4 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_6_9p (r : Model) (b0 : ¬q832 r) (b1 : ¬q833 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 6 9 :=
  cut r 4 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_10_6p (r : Model) (b0 : ¬q1045 r) (b1 : ¬q1046 r) : ¬Clash r.a r.g r.d 5 7 10 6 :=
  cut r 5 7 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_8_10_6p (r : Model) (b0 : ¬q1129 r) (b1 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 10 6 :=
  cut r 5 8 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_8_6p (r : Model) (b0 : ¬q1194 r) (b1 : ¬q1196 r) : ¬Clash r.a r.g r.d 5 9 8 6 :=
  cut r 5 9 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_10_8_6p (r : Model) (b0 : ¬q1246 r) (b1 : ¬q1248 r) : ¬Clash r.a r.g r.d 5 10 8 6 :=
  cut r 5 10 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_9_6p (r : Model) (b0 : ¬q1246 r) (b1 : ¬q1247 r) : ¬Clash r.a r.g r.d 5 10 9 6 :=
  cut r 5 10 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_0_6_7p (r : Model) (b0 : ¬q159 r) (b1 : ¬q161 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 6 7 :=
  cut r 5 0 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_7_6p (r : Model) (b0 : ¬q781 r) (b1 : ¬q784 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 7 6 :=
  cut r 0 5 7 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_8_7p (r : Model) (b0 : ¬q155 r) (b1 : ¬q161 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 8 7 :=
  cut r 5 0 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_7_8p (r : Model) (b0 : ¬q775 r) (b1 : ¬q784 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 7 8 :=
  cut r 0 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_8_7p (r : Model) (b0 : ¬q317 r) (b1 : ¬q320 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 8 7 :=
  cut r 5 1 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_7_8p (r : Model) (b0 : ¬q795 r) (b1 : ¬q798 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 7 8 :=
  cut r 1 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_6_7p (r : Model) (b0 : ¬q586 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 6 7 :=
  cut r 5 3 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_6p (r : Model) (b0 : ¬q821 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 7 6 :=
  cut r 3 5 7 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_7p (r : Model) (b0 : ¬q713 r) (b1 : ¬q715 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 9 7 :=
  cut r 5 4 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_7_9p (r : Model) (b0 : ¬q831 r) (b1 : ¬q833 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 7 9 :=
  cut r 4 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_10_7p (r : Model) (b0 : ¬q950 r) (b1 : ¬q951 r) : ¬Clash r.a r.g r.d 5 6 10 7 :=
  cut r 5 6 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_5_7_10p (r : Model) (b0 : ¬q844 r) (b1 : ¬q845 r) : ¬Clash r.a r.g r.d 6 5 7 10 :=
  cut r 6 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_8_9_7p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 9 7 :=
  cut r 5 8 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_10_7p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 10 7 :=
  cut r 5 8 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_8_7p (r : Model) (b0 : ¬q1193 r) (b1 : ¬q1196 r) : ¬Clash r.a r.g r.d 5 9 8 7 :=
  cut r 5 9 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_10_7p (r : Model) (b0 : ¬q1193 r) (b1 : ¬q1195 r) : ¬Clash r.a r.g r.d 5 9 10 7 :=
  cut r 5 9 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut5_10_6_7p (r : Model) (b0 : ¬q1247 r) (b1 : ¬q1248 r) : ¬Clash r.a r.g r.d 5 10 6 7 :=
  cut r 5 10 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_8_7p (r : Model) (b0 : ¬q1245 r) (b1 : ¬q1248 r) : ¬Clash r.a r.g r.d 5 10 8 7 :=
  cut r 5 10 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_9_7p (r : Model) (b0 : ¬q1245 r) (b1 : ¬q1247 r) : ¬Clash r.a r.g r.d 5 10 9 7 :=
  cut r 5 10 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_0_6_8p (r : Model) (b0 : ¬q157 r) (b1 : ¬q161 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 6 8 :=
  cut r 5 0 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_8_6p (r : Model) (b0 : ¬q778 r) (b1 : ¬q784 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 8 6 :=
  cut r 0 5 8 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_9_8p (r : Model) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 9 8 :=
  cut r 5 0 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_8_9p (r : Model) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 8 9 :=
  cut r 0 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_6_8p (r : Model) (b0 : ¬q585 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 6 8 :=
  cut r 5 3 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_8_6p (r : Model) (b0 : ¬q820 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 8 6 :=
  cut r 3 5 8 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_8p (r : Model) (b0 : ¬q713 r) (b1 : ¬q716 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 7 8 :=
  cut r 5 4 7 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_8_7p (r : Model) (b0 : ¬q831 r) (b1 : ¬q834 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 8 7 :=
  cut r 4 5 8 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_8p (r : Model) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 9 8 :=
  cut r 5 4 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_8_9p (r : Model) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 8 9 :=
  cut r 4 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_10_8p (r : Model) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 10 8 :=
  cut r 5 4 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_8_10p (r : Model) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 8 10 :=
  cut r 4 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_6_9_8p (r : Model) (b0 : ¬q949 r) (b1 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 9 8 :=
  cut r 5 6 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_8_9p (r : Model) (b0 : ¬q843 r) (b1 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 8 9 :=
  cut r 6 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_6_8p (r : Model) (b0 : ¬q1046 r) (b1 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 6 8 :=
  cut r 5 7 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_10_8p (r : Model) (b0 : ¬q1193 r) (b1 : ¬q1194 r) : ¬Clash r.a r.g r.d 5 9 10 8 :=
  cut r 5 9 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut5_10_9_8p (r : Model) (b0 : ¬q1245 r) (b1 : ¬q1246 r) : ¬Clash r.a r.g r.d 5 10 9 8 :=
  cut r 5 10 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_0_10_9p (r : Model) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q159 r) : ¬Clash r.a r.g r.d 5 0 10 9 :=
  cut r 5 0 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_5_9_10p (r : Model) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q781 r) : ¬Clash r.a r.g r.d 0 5 9 10 :=
  cut r 0 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_6_9p (r : Model) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 6 9 :=
  cut r 5 3 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_6p (r : Model) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 9 6 :=
  cut r 3 5 9 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_6_9p (r : Model) (b0 : ¬q714 r) (b1 : ¬q715 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 6 9 :=
  cut r 5 4 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_6p (r : Model) (b0 : ¬q832 r) (b1 : ¬q833 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 9 6 :=
  cut r 4 5 9 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_9p (r : Model) (b0 : ¬q713 r) (b1 : ¬q715 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 7 9 :=
  cut r 5 4 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_7p (r : Model) (b0 : ¬q831 r) (b1 : ¬q833 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 9 7 :=
  cut r 4 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_8_9p (r : Model) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 8 9 :=
  cut r 5 4 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_8p (r : Model) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 9 8 :=
  cut r 4 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_10_9p (r : Model) (b0 : ¬q949 r) (b1 : ¬q950 r) : ¬Clash r.a r.g r.d 5 6 10 9 :=
  cut r 5 6 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_5_9_10p (r : Model) (b0 : ¬q843 r) (b1 : ¬q844 r) : ¬Clash r.a r.g r.d 6 5 9 10 :=
  cut r 6 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_7_6_9p (r : Model) (b0 : ¬q1045 r) (b1 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 6 9 :=
  cut r 5 7 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_8_9p (r : Model) (b0 : ¬q1044 r) (b1 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 8 9 :=
  cut r 5 7 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_9_8p (r : Model) (b0 : ¬q856 r) : ¬Clash r.a r.g r.d 7 5 9 8 :=
  cut r 7 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_7_9p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 7 9 :=
  cut r 5 8 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_10_9p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1129 r) : ¬Clash r.a r.g r.d 5 8 10 9 :=
  cut r 5 8 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut8_5_9_10p (r : Model)  : ¬Clash r.a r.g r.d 8 5 9 10 :=
  cut r 8 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_6_9p (r : Model) (b0 : ¬q1246 r) (b1 : ¬q1247 r) : ¬Clash r.a r.g r.d 5 10 6 9 :=
  cut r 5 10 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_7_9p (r : Model) (b0 : ¬q1245 r) (b1 : ¬q1247 r) : ¬Clash r.a r.g r.d 5 10 7 9 :=
  cut r 5 10 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_8_9p (r : Model) (b0 : ¬q1245 r) (b1 : ¬q1246 r) : ¬Clash r.a r.g r.d 5 10 8 9 :=
  cut r 5 10 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_4_6_10p (r : Model) (b0 : ¬q714 r) (b1 : ¬q715 r) (b2 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 6 10 :=
  cut r 5 4 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_6p (r : Model) (b0 : ¬q832 r) (b1 : ¬q833 r) (b2 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 10 6 :=
  cut r 4 5 10 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_7_10p (r : Model) (b0 : ¬q713 r) (b1 : ¬q715 r) (b2 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 7 10 :=
  cut r 5 4 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_7p (r : Model) (b0 : ¬q831 r) (b1 : ¬q833 r) (b2 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 10 7 :=
  cut r 4 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_8_10p (r : Model) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 8 10 :=
  cut r 5 4 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_8p (r : Model) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 10 8 :=
  cut r 4 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_9_10p (r : Model) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q715 r) : ¬Clash r.a r.g r.d 5 4 9 10 :=
  cut r 5 4 9 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_9p (r : Model) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) : ¬Clash r.a r.g r.d 4 5 10 9 :=
  cut r 4 5 10 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_6_8_10p (r : Model) (b0 : ¬q949 r) (b1 : ¬q951 r) : ¬Clash r.a r.g r.d 5 6 8 10 :=
  cut r 5 6 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_10_8p (r : Model) (b0 : ¬q843 r) (b1 : ¬q845 r) : ¬Clash r.a r.g r.d 6 5 10 8 :=
  cut r 6 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_7_6_10p (r : Model) (b0 : ¬q1045 r) (b1 : ¬q1046 r) : ¬Clash r.a r.g r.d 5 7 6 10 :=
  cut r 5 7 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_8_7_10p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 7 10 :=
  cut r 5 8 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_8_9_10p (r : Model) (b0 : ¬q1128 r) (b1 : ¬q1129 r) : ¬Clash r.a r.g r.d 5 8 9 10 :=
  cut r 5 8 9 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut8_5_10_9p (r : Model)  : ¬Clash r.a r.g r.d 8 5 10 9 :=
  cut r 8 5 10 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_6_10p (r : Model) (b0 : ¬q1194 r) (b1 : ¬q1195 r) : ¬Clash r.a r.g r.d 5 9 6 10 :=
  cut r 5 9 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut5_9_7_10p (r : Model) (b0 : ¬q1193 r) (b1 : ¬q1195 r) : ¬Clash r.a r.g r.d 5 9 7 10 :=
  cut r 5 9 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut5_9_8_10p (r : Model) (b0 : ¬q1193 r) (b1 : ¬q1194 r) : ¬Clash r.a r.g r.d 5 9 8 10 :=
  cut r 5 9 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_1_6_up (r : Model) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q248 r) (b2 : ¬q251 r) (b3 : ¬q254 r) (b4 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 6 u :=
  cut r 0 1 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_z_6p (r : Model) (z : Fin 11) (b0 : ¬q28 r) (b1 : ¬q38 r) (b2 : ¬q43 r) (b3 : ¬q48 r) (b4 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 z 6 :=
  cut r 1 0 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_6_up (r : Model) (u : Fin 11) (b0 : ¬q380 r) (b1 : ¬q386 r) (b2 : ¬q389 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 6 u :=
  cut r 0 2 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_z_6p (r : Model) (z : Fin 11) (b0 : ¬q72 r) (b1 : ¬q76 r) (b2 : ¬q78 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 z 6 :=
  cut r 2 0 z 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_6_up (r : Model) (u : Fin 11) (b0 : ¬q515 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 6 u :=
  cut r 0 3 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_z_6p (r : Model) (z : Fin 11) (b0 : ¬q101 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 z 6 :=
  cut r 3 0 z 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_7_6_5p (r : Model) (b0 : ¬q992 r) (b1 : ¬q995 r) (b2 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 6 5 :=
  cut r 0 7 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_6_5p (r : Model) (b0 : ¬q1081 r) (b1 : ¬q1084 r) (b2 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 6 5 :=
  cut r 0 8 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_5p (r : Model) (b0 : ¬q1157 r) (b1 : ¬q1159 r) (b2 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 6 5 :=
  cut r 0 9 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_5p (r : Model) (b0 : ¬q1215 r) (b1 : ¬q1217 r) (b2 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 6 5 :=
  cut r 0 10 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_6_7p (r : Model) (b0 : ¬q1077 r) (b1 : ¬q1084 r) (b2 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 6 7 :=
  cut r 0 8 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_7p (r : Model) (b0 : ¬q1153 r) (b1 : ¬q1159 r) (b2 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 6 7 :=
  cut r 0 9 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_7p (r : Model) (b0 : ¬q1211 r) (b1 : ¬q1217 r) (b2 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 6 7 :=
  cut r 0 10 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_7_6_8p (r : Model) (b0 : ¬q987 r) (b1 : ¬q995 r) (b2 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 6 8 :=
  cut r 0 7 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_8p (r : Model) (b0 : ¬q1153 r) (b1 : ¬q1157 r) (b2 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 6 8 :=
  cut r 0 9 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_8p (r : Model) (b0 : ¬q1211 r) (b1 : ¬q1215 r) (b2 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 6 8 :=
  cut r 0 10 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_7_6_9p (r : Model) (b0 : ¬q987 r) (b1 : ¬q992 r) (b2 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 6 9 :=
  cut r 0 7 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_6_9p (r : Model) (b0 : ¬q1077 r) (b1 : ¬q1081 r) (b2 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 6 9 :=
  cut r 0 8 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_9p (r : Model) (b0 : ¬q1211 r) (b1 : ¬q1215 r) (b2 : ¬q1217 r) : ¬Clash r.a r.g r.d 0 10 6 9 :=
  cut r 0 10 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_7_6_10p (r : Model) (b0 : ¬q987 r) (b1 : ¬q992 r) (b2 : ¬q995 r) : ¬Clash r.a r.g r.d 0 7 6 10 :=
  cut r 0 7 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_9_6_10p (r : Model) (b0 : ¬q1153 r) (b1 : ¬q1157 r) (b2 : ¬q1159 r) : ¬Clash r.a r.g r.d 0 9 6 10 :=
  cut r 0 9 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_6_5p (r : Model) (b0 : ¬q1006 r) (b1 : ¬q1007 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 6 5 :=
  cut r 1 7 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_6_5p (r : Model) (b0 : ¬q1094 r) (b1 : ¬q1095 r) (b2 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 6 5 :=
  cut r 1 8 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_6_5p (r : Model) (b0 : ¬q1167 r) (b1 : ¬q1168 r) (b2 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 6 5 :=
  cut r 1 9 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_10_6_7p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1224 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 6 7 :=
  cut r 1 10 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_7_6_8p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1007 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 6 8 :=
  cut r 1 7 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_10_6_8p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1223 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 6 8 :=
  cut r 1 10 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_7_6_9p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1006 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 6 9 :=
  cut r 1 7 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_6_10p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1006 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 6 10 :=
  cut r 1 7 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_9_6_10p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1167 r) (b2 : ¬q1168 r) : ¬Clash r.a r.g r.d 1 9 6 10 :=
  cut r 1 9 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_6_5p (r : Model) (b0 : ¬q1174 r) (b1 : ¬q1175 r) (b2 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 6 5 :=
  cut r 2 9 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_6_7p (r : Model) (b0 : ¬q1172 r) (b1 : ¬q1175 r) (b2 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 6 7 :=
  cut r 2 9 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_6_5p (r : Model) (b0 : ¬q1036 r) (b1 : ¬q1037 r) (b2 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 6 5 :=
  cut r 4 7 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_6_7p (r : Model) (b0 : ¬q1195 r) (b1 : ¬q1196 r) : ¬Clash r.a r.g r.d 5 9 6 7 :=
  cut r 5 9 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_10_6_8p (r : Model) (b0 : ¬q1246 r) (b1 : ¬q1248 r) : ¬Clash r.a r.g r.d 5 10 6 8 :=
  cut r 5 10 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_8_6_9p (r : Model) (b0 : ¬q1129 r) (b1 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 6 9 :=
  cut r 5 8 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_6_10p (r : Model) (b0 : ¬q1129 r) (b1 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 6 10 :=
  cut r 5 8 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_0_8_7p (r : Model) (b0 : ¬q181 r) (b1 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 8 7 :=
  cut r 6 0 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_6_7_8p (r : Model) (b0 : ¬q886 r) (b1 : ¬q895 r) (b2 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 7 8 :=
  cut r 0 6 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_8_7p (r : Model) (b0 : ¬q728 r) (b1 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 8 7 :=
  cut r 6 4 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_7_8p (r : Model) (b0 : ¬q938 r) (b1 : ¬q941 r) (b2 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 7 8 :=
  cut r 4 6 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_10_7p (r : Model) (b0 : ¬q727 r) (b1 : ¬q728 r) : ¬Clash r.a r.g r.d 6 4 10 7 :=
  cut r 6 4 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_7_10p (r : Model) (b0 : ¬q938 r) (b1 : ¬q940 r) (b2 : ¬q941 r) : ¬Clash r.a r.g r.d 4 6 7 10 :=
  cut r 4 6 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_8_7p (r : Model) (b0 : ¬q845 r) (b1 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 8 7 :=
  cut r 6 5 8 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_7_8p (r : Model) (b0 : ¬q951 r) (b1 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 7 8 :=
  cut r 5 6 7 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_9_7p (r : Model) (b0 : ¬q844 r) (b1 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 9 7 :=
  cut r 6 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_7_9p (r : Model) (b0 : ¬q950 r) (b1 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 7 9 :=
  cut r 5 6 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_10_7p (r : Model) (b0 : ¬q844 r) (b1 : ¬q845 r) : ¬Clash r.a r.g r.d 6 5 10 7 :=
  cut r 6 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_6_7_10p (r : Model) (b0 : ¬q950 r) (b1 : ¬q951 r) : ¬Clash r.a r.g r.d 5 6 7 10 :=
  cut r 5 6 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_8_10_7p (r : Model) (b0 : ¬q1137 r) : ¬Clash r.a r.g r.d 6 8 10 7 :=
  cut r 6 8 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_9_10_7p (r : Model) (b0 : ¬q1200 r) : ¬Clash r.a r.g r.d 6 9 10 7 :=
  cut r 6 9 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut6_10_8_7p (r : Model) (b0 : ¬q1252 r) : ¬Clash r.a r.g r.d 6 10 8 7 :=
  cut r 6 10 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_3_7_8p (r : Model) (b0 : ¬q599 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 7 8 :=
  cut r 6 3 7 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_8_7p (r : Model) (b0 : ¬q927 r) (b1 : ¬q930 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 8 7 :=
  cut r 3 6 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_9_8p (r : Model) (b0 : ¬q597 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 9 8 :=
  cut r 6 3 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_8_9p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 8 9 :=
  cut r 3 6 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_10_8p (r : Model) (b0 : ¬q597 r) (b1 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 10 8 :=
  cut r 6 3 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_6_8_10p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 8 10 :=
  cut r 3 6 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_4_9_8p (r : Model) (b0 : ¬q726 r) (b1 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 9 8 :=
  cut r 6 4 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_8_9p (r : Model) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 8 9 :=
  cut r 4 6 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_10_8p (r : Model) (b0 : ¬q726 r) (b1 : ¬q728 r) : ¬Clash r.a r.g r.d 6 4 10 8 :=
  cut r 6 4 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_8_10p (r : Model) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q941 r) : ¬Clash r.a r.g r.d 4 6 8 10 :=
  cut r 4 6 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_7_8p (r : Model) (b0 : ¬q845 r) (b1 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 7 8 :=
  cut r 6 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_8_7p (r : Model) (b0 : ¬q951 r) (b1 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 8 7 :=
  cut r 5 6 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_9_8p (r : Model) (b0 : ¬q843 r) (b1 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 9 8 :=
  cut r 6 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_8_9p (r : Model) (b0 : ¬q949 r) (b1 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 8 9 :=
  cut r 5 6 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_9_7_8p (r : Model) (b0 : ¬q1201 r) : ¬Clash r.a r.g r.d 6 9 7 8 :=
  cut r 6 9 7 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_9_10_8p (r : Model) (b0 : ¬q1199 r) : ¬Clash r.a r.g r.d 6 9 10 8 :=
  cut r 6 9 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut6_10_7_8p (r : Model) (b0 : ¬q1252 r) : ¬Clash r.a r.g r.d 6 10 7 8 :=
  cut r 6 10 7 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_10_9_8p (r : Model) (b0 : ¬q1250 r) : ¬Clash r.a r.g r.d 6 10 9 8 :=
  cut r 6 10 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_0_10_9p (r : Model) (b0 : ¬q177 r) (b1 : ¬q179 r) : ¬Clash r.a r.g r.d 6 0 10 9 :=
  cut r 6 0 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_6_9_10p (r : Model) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q892 r) : ¬Clash r.a r.g r.d 0 6 9 10 :=
  cut r 0 6 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_3_7_9p (r : Model) (b0 : ¬q598 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 7 9 :=
  cut r 6 3 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_9_7p (r : Model) (b0 : ¬q927 r) (b1 : ¬q929 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 9 7 :=
  cut r 3 6 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_8_9p (r : Model) (b0 : ¬q597 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 8 9 :=
  cut r 6 3 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_9_8p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 9 8 :=
  cut r 3 6 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_10_9p (r : Model) (b0 : ¬q597 r) (b1 : ¬q598 r) : ¬Clash r.a r.g r.d 6 3 10 9 :=
  cut r 6 3 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_6_9_10p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) : ¬Clash r.a r.g r.d 3 6 9 10 :=
  cut r 3 6 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_7_10_9p (r : Model) (b0 : ¬q1053 r) : ¬Clash r.a r.g r.d 6 7 10 9 :=
  cut r 6 7 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut7_6_9_10p (r : Model) (b0 : ¬q959 r) : ¬Clash r.a r.g r.d 7 6 9 10 :=
  cut r 7 6 9 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_8_7_9p (r : Model) (b0 : ¬q1138 r) : ¬Clash r.a r.g r.d 6 8 7 9 :=
  cut r 6 8 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_10_7_9p (r : Model) (b0 : ¬q1251 r) : ¬Clash r.a r.g r.d 6 10 7 9 :=
  cut r 6 10 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_10_8_9p (r : Model) (b0 : ¬q1250 r) : ¬Clash r.a r.g r.d 6 10 8 9 :=
  cut r 6 10 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_3_7_10p (r : Model) (b0 : ¬q598 r) (b1 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 7 10 :=
  cut r 6 3 7 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_10_7p (r : Model) (b0 : ¬q927 r) (b1 : ¬q929 r) (b2 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 10 7 :=
  cut r 3 6 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_3_8_10p (r : Model) (b0 : ¬q597 r) (b1 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 8 10 :=
  cut r 6 3 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_10_8p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 10 8 :=
  cut r 3 6 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_4_8_10p (r : Model) (b0 : ¬q726 r) (b1 : ¬q728 r) : ¬Clash r.a r.g r.d 6 4 8 10 :=
  cut r 6 4 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_6_10_8p (r : Model) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q941 r) : ¬Clash r.a r.g r.d 4 6 10 8 :=
  cut r 4 6 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_7_9_10p (r : Model) (b0 : ¬q1053 r) : ¬Clash r.a r.g r.d 6 7 9 10 :=
  cut r 6 7 9 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut7_6_10_9p (r : Model) (b0 : ¬q959 r) : ¬Clash r.a r.g r.d 7 6 10 9 :=
  cut r 7 6 10 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_8_7_10p (r : Model) (b0 : ¬q1137 r) : ¬Clash r.a r.g r.d 6 8 7 10 :=
  cut r 6 8 7 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_9_7_10p (r : Model) (b0 : ¬q1200 r) : ¬Clash r.a r.g r.d 6 9 7 10 :=
  cut r 6 9 7 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut6_9_8_10p (r : Model) (b0 : ¬q1199 r) : ¬Clash r.a r.g r.d 6 9 8 10 :=
  cut r 6 9 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_8_7_5p (r : Model) (b0 : ¬q1079 r) (b1 : ¬q1084 r) (b2 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 7 5 :=
  cut r 0 8 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_7_5p (r : Model) (b0 : ¬q1155 r) (b1 : ¬q1159 r) (b2 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 7 5 :=
  cut r 0 9 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_7_5p (r : Model) (b0 : ¬q1213 r) (b1 : ¬q1217 r) (b2 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 7 5 :=
  cut r 0 10 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_7_6p (r : Model) (b0 : ¬q1077 r) (b1 : ¬q1084 r) (b2 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 7 6 :=
  cut r 0 8 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
