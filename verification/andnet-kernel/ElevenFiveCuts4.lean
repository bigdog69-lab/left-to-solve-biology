import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut1_5_9_7p (r : Model) (b0 : ¬q795 r) (b1 : ¬q797 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 9 7 :=
  cut r 1 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_7_9p (r : Model) (b0 : ¬q317 r) (b1 : ¬q319 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 7 9 :=
  cut r 5 1 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_10_7p (r : Model) (b0 : ¬q795 r) (b1 : ¬q797 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 10 7 :=
  cut r 1 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_1_7_10p (r : Model) (b0 : ¬q317 r) (b1 : ¬q319 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 7 10 :=
  cut r 5 1 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_8_7p (r : Model) (b0 : ¬q905 r) (b1 : ¬q908 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 8 7 :=
  cut r 1 6 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_7_8p (r : Model) (b0 : ¬q332 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 7 8 :=
  cut r 6 1 7 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_9_7p (r : Model) (b0 : ¬q905 r) (b1 : ¬q907 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 9 7 :=
  cut r 1 6 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_7_9p (r : Model) (b0 : ¬q331 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 7 9 :=
  cut r 6 1 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_10_7p (r : Model) (b0 : ¬q905 r) (b1 : ¬q907 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 10 7 :=
  cut r 1 6 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_1_7_10p (r : Model) (b0 : ¬q331 r) (b1 : ¬q332 r) : ¬Clash r.a r.g r.d 6 1 7 10 :=
  cut r 6 1 7 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_9_7p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 9 7 :=
  cut r 1 8 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_10_7p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1095 r) : ¬Clash r.a r.g r.d 1 8 10 7 :=
  cut r 1 8 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_9_8_7p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 8 7 :=
  cut r 1 9 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1144 r) : ¬Clash r.a r.g r.d 7 8 z 9 :=
  cut r 7 8 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1062 r) : ¬Clash r.a r.g r.d 8 7 9 u :=
  cut r 8 7 9 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_10_7p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1168 r) : ¬Clash r.a r.g r.d 1 9 10 7 :=
  cut r 1 9 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_8_7p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 8 7 :=
  cut r 1 10 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut7_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1143 r) : ¬Clash r.a r.g r.d 7 8 z 10 :=
  cut r 7 8 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1061 r) : ¬Clash r.a r.g r.d 8 7 10 u :=
  cut r 8 7 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_9_7p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1224 r) : ¬Clash r.a r.g r.d 1 10 9 7 :=
  cut r 1 10 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut7_9_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1204 r) : ¬Clash r.a r.g r.d 7 9 z 10 :=
  cut r 7 9 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_7_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 7 10 u :=
  cut r 9 7 10 u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_9_8p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 9 8 :=
  cut r 1 0 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_8_9p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 8 9 :=
  cut r 0 1 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_8_up (r : Model) (u : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1157 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 8 u :=
  cut r 0 9 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_10_8p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q48 r) : ¬Clash r.a r.g r.d 1 0 10 8 :=
  cut r 1 0 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_8_10p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q254 r) : ¬Clash r.a r.g r.d 0 1 8 10 :=
  cut r 0 1 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_8_up (r : Model) (u : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1215 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 8 u :=
  cut r 0 10 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_6_8p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q408 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 6 8 :=
  cut r 1 2 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_8_6p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q273 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 8 6 :=
  cut r 2 1 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_8_up (r : Model) (u : Fin 11) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q919 r) (b3 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 8 u :=
  cut r 2 6 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q465 r) (b1 : ¬q467 r) (b2 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 z 8 :=
  cut r 6 2 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_9_8p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 9 8 :=
  cut r 1 2 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_8_9p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 8 9 :=
  cut r 2 1 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_10_8p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 10 8 :=
  cut r 1 2 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_8_10p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 8 10 :=
  cut r 2 1 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_6_8p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 6 8 :=
  cut r 1 3 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_8_6p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 8 6 :=
  cut r 3 1 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_8_up (r : Model) (u : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q930 r) (b3 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 8 u :=
  cut r 3 6 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q597 r) (b1 : ¬q599 r) (b2 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 z 8 :=
  cut r 6 3 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_7_8p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 7 8 :=
  cut r 1 3 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_8_7p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 8 7 :=
  cut r 3 1 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_8_up (r : Model) (u : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1027 r) (b3 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 8 u :=
  cut r 3 7 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q610 r) (b1 : ¬q611 r) : ¬Clash r.a r.g r.d 7 3 z 8 :=
  cut r 7 3 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_9_8p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 9 8 :=
  cut r 1 3 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_8_9p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 8 9 :=
  cut r 3 1 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_10_8p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 10 8 :=
  cut r 1 3 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_8_10p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 8 10 :=
  cut r 3 1 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_6_8p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 6 8 :=
  cut r 1 4 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_6p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 8 6 :=
  cut r 4 1 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_8_up (r : Model) (u : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q941 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 8 u :=
  cut r 4 6 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_z_8p (r : Model) (z : Fin 11) (b0 : ¬q726 r) (b1 : ¬q728 r) (b2 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 z 8 :=
  cut r 6 4 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_8p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 7 8 :=
  cut r 1 4 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_7p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 8 7 :=
  cut r 4 1 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_8_up (r : Model) (u : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1037 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 8 u :=
  cut r 4 7 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_z_8p (r : Model) (z : Fin 11) (b0 : ¬q739 r) (b1 : ¬q740 r) : ¬Clash r.a r.g r.d 7 4 z 8 :=
  cut r 7 4 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_8p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 9 8 :=
  cut r 1 4 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_9p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 8 9 :=
  cut r 4 1 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_10_8p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 10 8 :=
  cut r 1 4 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_1_8_10p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 8 10 :=
  cut r 4 1 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_9_8p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 9 8 :=
  cut r 1 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_8_9p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 8 9 :=
  cut r 5 1 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_10_8p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 10 8 :=
  cut r 1 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_1_8_10p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 8 10 :=
  cut r 5 1 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_7_8p (r : Model) (b0 : ¬q905 r) (b1 : ¬q908 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 7 8 :=
  cut r 1 6 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_8_7p (r : Model) (b0 : ¬q332 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 8 7 :=
  cut r 6 1 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_7_8_up (r : Model) (u : Fin 11) (b0 : ¬q1054 r) (b1 : ¬q1055 r) : ¬Clash r.a r.g r.d 6 7 8 u :=
  cut r 6 7 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_6_z_8p (r : Model) (z : Fin 11) (b0 : ¬q960 r) (b1 : ¬q961 r) : ¬Clash r.a r.g r.d 7 6 z 8 :=
  cut r 7 6 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_9_8p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 9 8 :=
  cut r 1 6 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_8_9p (r : Model) (b0 : ¬q330 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 8 9 :=
  cut r 6 1 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_10_8p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 10 8 :=
  cut r 1 6 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_1_8_10p (r : Model) (b0 : ¬q330 r) (b1 : ¬q332 r) : ¬Clash r.a r.g r.d 6 1 8 10 :=
  cut r 6 1 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_9_8p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 9 8 :=
  cut r 1 7 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_1_8_9p (r : Model) (b0 : ¬q344 r) : ¬Clash r.a r.g r.d 7 1 8 9 :=
  cut r 7 1 8 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_10_8p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 10 8 :=
  cut r 1 7 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_1_8_10p (r : Model) (b0 : ¬q343 r) : ¬Clash r.a r.g r.d 7 1 8 10 :=
  cut r 7 1 8 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_9_10_8p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1166 r) (b2 : ¬q1167 r) : ¬Clash r.a r.g r.d 1 9 10 8 :=
  cut r 1 9 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_9_8p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1222 r) (b2 : ¬q1223 r) : ¬Clash r.a r.g r.d 1 10 9 8 :=
  cut r 1 10 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut8_9_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 8 9 z 10 :=
  cut r 8 9 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_8_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 8 10 u :=
  cut r 9 8 10 u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_10_9p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q43 r) : ¬Clash r.a r.g r.d 1 0 10 9 :=
  cut r 1 0 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_9_10p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q251 r) : ¬Clash r.a r.g r.d 0 1 9 10 :=
  cut r 0 1 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_9_up (r : Model) (u : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1215 r) (b3 : ¬q1217 r) : ¬Clash r.a r.g r.d 0 10 9 u :=
  cut r 0 10 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_6_9p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 6 9 :=
  cut r 1 2 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_9_6p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 9 6 :=
  cut r 2 1 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q918 r) (b3 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 9 u :=
  cut r 2 6 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q465 r) (b1 : ¬q466 r) (b2 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 z 9 :=
  cut r 6 2 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_7_9p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q407 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 7 9 :=
  cut r 1 2 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_9_7p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q272 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 9 7 :=
  cut r 2 1 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1016 r) (b3 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 9 u :=
  cut r 2 7 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q477 r) (b1 : ¬q479 r) : ¬Clash r.a r.g r.d 7 2 z 9 :=
  cut r 7 2 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_8_9p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 8 9 :=
  cut r 1 2 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_9_8p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 9 8 :=
  cut r 2 1 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1103 r) (b3 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 9 u :=
  cut r 2 8 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q489 r) : ¬Clash r.a r.g r.d 8 2 z 9 :=
  cut r 8 2 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_10_9p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q407 r) : ¬Clash r.a r.g r.d 1 2 10 9 :=
  cut r 1 2 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_9_10p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q272 r) : ¬Clash r.a r.g r.d 2 1 9 10 :=
  cut r 2 1 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_5_9p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 5 9 :=
  cut r 1 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_9_5p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 9 5 :=
  cut r 3 1 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 9 u :=
  cut r 3 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 z 9 :=
  cut r 5 3 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_6_9p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 6 9 :=
  cut r 1 3 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_9_6p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 9 6 :=
  cut r 3 1 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) (b3 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 9 u :=
  cut r 3 6 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q597 r) (b1 : ¬q598 r) (b2 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 z 9 :=
  cut r 6 3 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_7_9p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 7 9 :=
  cut r 1 3 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_9_7p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 9 7 :=
  cut r 3 1 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) (b3 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 9 u :=
  cut r 3 7 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q609 r) (b1 : ¬q611 r) : ¬Clash r.a r.g r.d 7 3 z 9 :=
  cut r 7 3 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_8_9p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 8 9 :=
  cut r 1 3 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_9_8p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 9 8 :=
  cut r 3 1 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) (b3 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 9 u :=
  cut r 3 8 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q621 r) : ¬Clash r.a r.g r.d 8 3 z 9 :=
  cut r 8 3 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_10_9p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q542 r) : ¬Clash r.a r.g r.d 1 3 10 9 :=
  cut r 1 3 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_9_10p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q289 r) : ¬Clash r.a r.g r.d 3 1 9 10 :=
  cut r 3 1 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_5_9p (r : Model) (b0 : ¬q672 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 5 9 :=
  cut r 1 4 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_5p (r : Model) (b0 : ¬q304 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 9 5 :=
  cut r 4 1 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) (b3 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 9 u :=
  cut r 4 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_z_9p (r : Model) (z : Fin 11) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q715 r) (b3 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 z 9 :=
  cut r 5 4 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_6_9p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 6 9 :=
  cut r 1 4 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_6p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 9 6 :=
  cut r 4 1 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q940 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 9 u :=
  cut r 4 6 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_z_9p (r : Model) (z : Fin 11) (b0 : ¬q726 r) (b1 : ¬q727 r) (b2 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 z 9 :=
  cut r 6 4 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_9p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 7 9 :=
  cut r 1 4 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_7p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 9 7 :=
  cut r 4 1 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1036 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 9 u :=
  cut r 4 7 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_z_9p (r : Model) (z : Fin 11) (b0 : ¬q738 r) (b1 : ¬q740 r) : ¬Clash r.a r.g r.d 7 4 z 9 :=
  cut r 7 4 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_8_9p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 8 9 :=
  cut r 1 4 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_8p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 9 8 :=
  cut r 4 1 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1119 r) (b1 : ¬q1120 r) (b2 : ¬q1121 r) (b3 : ¬q1123 r) : ¬Clash r.a r.g r.d 4 8 9 u :=
  cut r 4 8 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_4_z_9p (r : Model) (z : Fin 11) (b0 : ¬q750 r) : ¬Clash r.a r.g r.d 8 4 z 9 :=
  cut r 8 4 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_10_9p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q674 r) : ¬Clash r.a r.g r.d 1 4 10 9 :=
  cut r 1 4 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_1_9_10p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q306 r) : ¬Clash r.a r.g r.d 4 1 9 10 :=
  cut r 4 1 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_6_9p (r : Model) (b0 : ¬q796 r) (b1 : ¬q797 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 6 9 :=
  cut r 1 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_9_6p (r : Model) (b0 : ¬q318 r) (b1 : ¬q319 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 9 6 :=
  cut r 5 1 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q949 r) (b1 : ¬q950 r) (b2 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 9 u :=
  cut r 5 6 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q843 r) (b1 : ¬q844 r) (b2 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 z 9 :=
  cut r 6 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_7_9p (r : Model) (b0 : ¬q795 r) (b1 : ¬q797 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 7 9 :=
  cut r 1 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_9_7p (r : Model) (b0 : ¬q317 r) (b1 : ¬q319 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 9 7 :=
  cut r 5 1 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1044 r) (b1 : ¬q1045 r) (b2 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 9 u :=
  cut r 5 7 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q854 r) (b1 : ¬q856 r) : ¬Clash r.a r.g r.d 7 5 z 9 :=
  cut r 7 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_8_9p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 8 9 :=
  cut r 1 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_9_8p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 9 8 :=
  cut r 5 1 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1129 r) (b2 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 9 u :=
  cut r 5 8 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q865 r) : ¬Clash r.a r.g r.d 8 5 z 9 :=
  cut r 8 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_10_9p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q797 r) : ¬Clash r.a r.g r.d 1 5 10 9 :=
  cut r 1 5 10 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_1_9_10p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q319 r) : ¬Clash r.a r.g r.d 5 1 9 10 :=
  cut r 5 1 9 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_7_9p (r : Model) (b0 : ¬q905 r) (b1 : ¬q907 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 7 9 :=
  cut r 1 6 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_9_7p (r : Model) (b0 : ¬q331 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 9 7 :=
  cut r 6 1 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_7_9_up (r : Model) (u : Fin 11) (b0 : ¬q1053 r) (b1 : ¬q1055 r) : ¬Clash r.a r.g r.d 6 7 9 u :=
  cut r 6 7 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_6_z_9p (r : Model) (z : Fin 11) (b0 : ¬q959 r) (b1 : ¬q961 r) : ¬Clash r.a r.g r.d 7 6 z 9 :=
  cut r 7 6 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_8_9p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 8 9 :=
  cut r 1 6 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_9_8p (r : Model) (b0 : ¬q330 r) (b1 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 9 8 :=
  cut r 6 1 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1136 r) (b1 : ¬q1138 r) : ¬Clash r.a r.g r.d 6 8 9 u :=
  cut r 6 8 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_6_z_9p (r : Model) (z : Fin 11) (b0 : ¬q969 r) : ¬Clash r.a r.g r.d 8 6 z 9 :=
  cut r 8 6 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_10_9p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q907 r) : ¬Clash r.a r.g r.d 1 6 10 9 :=
  cut r 1 6 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_1_9_10p (r : Model) (b0 : ¬q330 r) (b1 : ¬q331 r) : ¬Clash r.a r.g r.d 6 1 9 10 :=
  cut r 6 1 9 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_8_9p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 8 9 :=
  cut r 1 7 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_1_9_8p (r : Model) (b0 : ¬q344 r) : ¬Clash r.a r.g r.d 7 1 9 8 :=
  cut r 7 1 9 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_8_9_up (r : Model) (u : Fin 11) (b0 : ¬q1144 r) : ¬Clash r.a r.g r.d 7 8 9 u :=
  cut r 7 8 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_7_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1062 r) : ¬Clash r.a r.g r.d 8 7 z 9 :=
  cut r 8 7 z 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_10_9p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1006 r) : ¬Clash r.a r.g r.d 1 7 10 9 :=
  cut r 1 7 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut7_1_9_10p (r : Model) (b0 : ¬q342 r) : ¬Clash r.a r.g r.d 7 1 9 10 :=
  cut r 7 1 9 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_10_9p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1094 r) : ¬Clash r.a r.g r.d 1 8 10 9 :=
  cut r 1 8 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut8_1_9_10p (r : Model)  : ¬Clash r.a r.g r.d 8 1 9 10 :=
  cut r 8 1 9 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_5_10p (r : Model) (b0 : ¬q405 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 5 10 :=
  cut r 1 2 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_5p (r : Model) (b0 : ¬q270 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 10 5 :=
  cut r 2 1 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) (b3 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 10 u :=
  cut r 2 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) (b3 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 z 10 :=
  cut r 5 2 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_6_10p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 6 10 :=
  cut r 1 2 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_6p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 10 6 :=
  cut r 2 1 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q918 r) (b3 : ¬q919 r) : ¬Clash r.a r.g r.d 2 6 10 u :=
  cut r 2 6 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q465 r) (b1 : ¬q466 r) (b2 : ¬q467 r) : ¬Clash r.a r.g r.d 6 2 z 10 :=
  cut r 6 2 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_7_10p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 7 10 :=
  cut r 1 2 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_7p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 10 7 :=
  cut r 2 1 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1016 r) (b3 : ¬q1017 r) : ¬Clash r.a r.g r.d 2 7 10 u :=
  cut r 2 7 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q477 r) (b1 : ¬q478 r) : ¬Clash r.a r.g r.d 7 2 z 10 :=
  cut r 7 2 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_8_10p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 8 10 :=
  cut r 1 2 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_8p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 10 8 :=
  cut r 2 1 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1103 r) (b3 : ¬q1104 r) : ¬Clash r.a r.g r.d 2 8 10 u :=
  cut r 2 8 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut8_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q488 r) : ¬Clash r.a r.g r.d 8 2 z 10 :=
  cut r 8 2 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_9_10p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q407 r) : ¬Clash r.a r.g r.d 1 2 9 10 :=
  cut r 1 2 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_9p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q272 r) : ¬Clash r.a r.g r.d 2 1 10 9 :=
  cut r 2 1 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1174 r) (b3 : ¬q1175 r) : ¬Clash r.a r.g r.d 2 9 10 u :=
  cut r 2 9 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_2_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 2 z 10 :=
  cut r 9 2 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_5_10p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 5 10 :=
  cut r 1 3 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_5p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 10 5 :=
  cut r 3 1 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) (b3 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 10 u :=
  cut r 3 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) (b3 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 z 10 :=
  cut r 5 3 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_6_10p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 6 10 :=
  cut r 1 3 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_6p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 10 6 :=
  cut r 3 1 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) (b3 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 10 u :=
  cut r 3 6 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q597 r) (b1 : ¬q598 r) (b2 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 z 10 :=
  cut r 6 3 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_7_10p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 7 10 :=
  cut r 1 3 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_7p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 10 7 :=
  cut r 3 1 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) (b3 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 10 u :=
  cut r 3 7 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q609 r) (b1 : ¬q610 r) : ¬Clash r.a r.g r.d 7 3 z 10 :=
  cut r 7 3 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_8_10p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 8 10 :=
  cut r 1 3 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_8p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 10 8 :=
  cut r 3 1 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) (b3 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 10 u :=
  cut r 3 8 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
end ElevenFiveSAT
