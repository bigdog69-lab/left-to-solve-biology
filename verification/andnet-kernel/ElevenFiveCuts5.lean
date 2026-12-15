import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut8_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q620 r) : ¬Clash r.a r.g r.d 8 3 z 10 :=
  cut r 8 3 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_9_10p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q542 r) : ¬Clash r.a r.g r.d 1 3 9 10 :=
  cut r 1 3 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_9p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q289 r) : ¬Clash r.a r.g r.d 3 1 10 9 :=
  cut r 3 1 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) (b3 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 10 u :=
  cut r 3 9 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_3_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 3 z 10 :=
  cut r 9 3 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_6_10p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 6 10 :=
  cut r 1 4 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_1_10_6p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 10 6 :=
  cut r 4 1 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q940 r) (b3 : ¬q941 r) : ¬Clash r.a r.g r.d 4 6 10 u :=
  cut r 4 6 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_4_z_10p (r : Model) (z : Fin 11) (b0 : ¬q726 r) (b1 : ¬q727 r) (b2 : ¬q728 r) : ¬Clash r.a r.g r.d 6 4 z 10 :=
  cut r 6 4 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_7_10p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q674 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 7 10 :=
  cut r 1 4 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_1_10_7p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q306 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 10 7 :=
  cut r 4 1 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1036 r) (b3 : ¬q1037 r) : ¬Clash r.a r.g r.d 4 7 10 u :=
  cut r 4 7 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_4_z_10p (r : Model) (z : Fin 11) (b0 : ¬q738 r) (b1 : ¬q739 r) : ¬Clash r.a r.g r.d 7 4 z 10 :=
  cut r 7 4 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_8_10p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 8 10 :=
  cut r 1 4 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_1_10_8p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 10 8 :=
  cut r 4 1 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1119 r) (b1 : ¬q1120 r) (b2 : ¬q1121 r) (b3 : ¬q1122 r) : ¬Clash r.a r.g r.d 4 8 10 u :=
  cut r 4 8 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut8_4_z_10p (r : Model) (z : Fin 11) (b0 : ¬q749 r) : ¬Clash r.a r.g r.d 8 4 z 10 :=
  cut r 8 4 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_9_10p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q674 r) : ¬Clash r.a r.g r.d 1 4 9 10 :=
  cut r 1 4 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut4_1_10_9p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q306 r) : ¬Clash r.a r.g r.d 4 1 10 9 :=
  cut r 4 1 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1186 r) (b1 : ¬q1187 r) (b2 : ¬q1188 r) (b3 : ¬q1189 r) : ¬Clash r.a r.g r.d 4 9 10 u :=
  cut r 4 9 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_4_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 4 z 10 :=
  cut r 9 4 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_6_10p (r : Model) (b0 : ¬q796 r) (b1 : ¬q797 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 6 10 :=
  cut r 1 5 6 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_1_10_6p (r : Model) (b0 : ¬q318 r) (b1 : ¬q319 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 10 6 :=
  cut r 5 1 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q949 r) (b1 : ¬q950 r) (b2 : ¬q951 r) : ¬Clash r.a r.g r.d 5 6 10 u :=
  cut r 5 6 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q843 r) (b1 : ¬q844 r) (b2 : ¬q845 r) : ¬Clash r.a r.g r.d 6 5 z 10 :=
  cut r 6 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_7_10p (r : Model) (b0 : ¬q795 r) (b1 : ¬q797 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 7 10 :=
  cut r 1 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_1_10_7p (r : Model) (b0 : ¬q317 r) (b1 : ¬q319 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 10 7 :=
  cut r 5 1 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1044 r) (b1 : ¬q1045 r) (b2 : ¬q1046 r) : ¬Clash r.a r.g r.d 5 7 10 u :=
  cut r 5 7 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q854 r) (b1 : ¬q855 r) : ¬Clash r.a r.g r.d 7 5 z 10 :=
  cut r 7 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_8_10p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 8 10 :=
  cut r 1 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_1_10_8p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 10 8 :=
  cut r 5 1 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1129 r) (b2 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 10 u :=
  cut r 5 8 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut8_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q864 r) : ¬Clash r.a r.g r.d 8 5 z 10 :=
  cut r 8 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_9_10p (r : Model) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q797 r) : ¬Clash r.a r.g r.d 1 5 9 10 :=
  cut r 1 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_1_10_9p (r : Model) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q319 r) : ¬Clash r.a r.g r.d 5 1 10 9 :=
  cut r 5 1 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1193 r) (b1 : ¬q1194 r) (b2 : ¬q1195 r) : ¬Clash r.a r.g r.d 5 9 10 u :=
  cut r 5 9 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_5_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 5 z 10 :=
  cut r 9 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_7_10p (r : Model) (b0 : ¬q905 r) (b1 : ¬q907 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 7 10 :=
  cut r 1 6 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_1_10_7p (r : Model) (b0 : ¬q331 r) (b1 : ¬q332 r) : ¬Clash r.a r.g r.d 6 1 10 7 :=
  cut r 6 1 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_7_10_up (r : Model) (u : Fin 11) (b0 : ¬q1053 r) (b1 : ¬q1054 r) : ¬Clash r.a r.g r.d 6 7 10 u :=
  cut r 6 7 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q959 r) (b1 : ¬q960 r) : ¬Clash r.a r.g r.d 7 6 z 10 :=
  cut r 7 6 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_8_10p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 8 10 :=
  cut r 1 6 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_1_10_8p (r : Model) (b0 : ¬q330 r) (b1 : ¬q332 r) : ¬Clash r.a r.g r.d 6 1 10 8 :=
  cut r 6 1 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1136 r) (b1 : ¬q1137 r) : ¬Clash r.a r.g r.d 6 8 10 u :=
  cut r 6 8 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut8_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q968 r) : ¬Clash r.a r.g r.d 8 6 z 10 :=
  cut r 8 6 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_9_10p (r : Model) (b0 : ¬q905 r) (b1 : ¬q906 r) (b2 : ¬q907 r) : ¬Clash r.a r.g r.d 1 6 9 10 :=
  cut r 1 6 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_1_10_9p (r : Model) (b0 : ¬q330 r) (b1 : ¬q331 r) : ¬Clash r.a r.g r.d 6 1 10 9 :=
  cut r 6 1 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1199 r) (b1 : ¬q1200 r) : ¬Clash r.a r.g r.d 6 9 10 u :=
  cut r 6 9 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_6_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 6 z 10 :=
  cut r 9 6 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_8_10p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 8 10 :=
  cut r 1 7 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_1_10_8p (r : Model) (b0 : ¬q343 r) : ¬Clash r.a r.g r.d 7 1 10 8 :=
  cut r 7 1 10 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_8_10_up (r : Model) (u : Fin 11) (b0 : ¬q1143 r) : ¬Clash r.a r.g r.d 7 8 10 u :=
  cut r 7 8 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut8_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1061 r) : ¬Clash r.a r.g r.d 8 7 z 10 :=
  cut r 8 7 z 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_9_10p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1005 r) (b2 : ¬q1006 r) : ¬Clash r.a r.g r.d 1 7 9 10 :=
  cut r 1 7 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut7_1_10_9p (r : Model) (b0 : ¬q342 r) : ¬Clash r.a r.g r.d 7 1 10 9 :=
  cut r 7 1 10 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut7_9_10_up (r : Model) (u : Fin 11) (b0 : ¬q1204 r) : ¬Clash r.a r.g r.d 7 9 10 u :=
  cut r 7 9 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_7_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 7 z 10 :=
  cut r 9 7 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_9_10p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1093 r) (b2 : ¬q1094 r) : ¬Clash r.a r.g r.d 1 8 9 10 :=
  cut r 1 8 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut8_1_10_9p (r : Model)  : ¬Clash r.a r.g r.d 8 1 10 9 :=
  cut r 8 1 10 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut8_9_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 8 9 10 u :=
  cut r 8 9 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut9_8_z_10p (r : Model) (z : Fin 11) : ¬Clash r.a r.g r.d 9 8 z 10 :=
  cut r 9 8 z 10
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun _ ne _ _ => ne rfl)

theorem cut2_0_5_up (r : Model) (u : Fin 11) (b0 : ¬q74 r) (b1 : ¬q76 r) (b2 : ¬q78 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 5 u :=
  cut r 2 0 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_5_up (r : Model) (u : Fin 11) (b0 : ¬q270 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) (b4 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 5 u :=
  cut r 2 1 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_z_5p (r : Model) (z : Fin 11) (b0 : ¬q383 r) (b1 : ¬q386 r) (b2 : ¬q389 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 z 5 :=
  cut r 0 2 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q248 r) (b3 : ¬q251 r) (b4 : ¬q254 r) (b5 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 z u :=
  cut r 0 1 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_5p (r : Model) (z : Fin 11) (b0 : ¬q405 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) (b4 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z 5 :=
  cut r 1 2 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_z_up (r : Model) (z : Fin 11) (u : Fin 11) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q38 r) (b3 : ¬q43 r) (b4 : ¬q48 r) (b5 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 z u :=
  cut r 1 0 z u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b5 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_6_up (r : Model) (u : Fin 11) (b0 : ¬q72 r) (b1 : ¬q76 r) (b2 : ¬q78 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 6 u :=
  cut r 2 0 6 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_6_up (r : Model) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) (b4 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 6 u :=
  cut r 2 1 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_z_6p (r : Model) (z : Fin 11) (b0 : ¬q380 r) (b1 : ¬q386 r) (b2 : ¬q389 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 z 6 :=
  cut r 0 2 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_6p (r : Model) (z : Fin 11) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) (b4 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z 6 :=
  cut r 1 2 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_7_up (r : Model) (u : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q78 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 7 u :=
  cut r 2 0 7 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q272 r) (b3 : ¬q273 r) (b4 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 7 u :=
  cut r 2 1 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q389 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 z 7 :=
  cut r 0 2 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q407 r) (b3 : ¬q408 r) (b4 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z 7 :=
  cut r 1 2 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q80 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 8 u :=
  cut r 2 0 8 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_8_up (r : Model) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q273 r) (b4 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 8 u :=
  cut r 2 1 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q392 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 z 8 :=
  cut r 0 2 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q408 r) (b4 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z 8 :=
  cut r 1 2 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q78 r) (b4 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 9 u :=
  cut r 2 0 9 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_1_9_up (r : Model) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q272 r) (b4 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 9 u :=
  cut r 2 1 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q389 r) (b4 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 z 9 :=
  cut r 0 2 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q407 r) (b4 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 z 9 :=
  cut r 1 2 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q78 r) (b4 : ¬q80 r) : ¬Clash r.a r.g r.d 2 0 10 u :=
  cut r 2 0 10 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_10_up (r : Model) (u : Fin 11) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q271 r) (b3 : ¬q272 r) (b4 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 10 u :=
  cut r 2 1 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q389 r) (b4 : ¬q392 r) : ¬Clash r.a r.g r.d 0 2 z 10 :=
  cut r 0 2 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q406 r) (b3 : ¬q407 r) (b4 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 z 10 :=
  cut r 1 2 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_3_5_up (r : Model) (u : Fin 11) (b0 : ¬q554 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 5 u :=
  cut r 2 3 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_5p (r : Model) (z : Fin 11) (b0 : ¬q422 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z 5 :=
  cut r 3 2 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_6_up (r : Model) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 6 u :=
  cut r 2 3 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_6p (r : Model) (z : Fin 11) (b0 : ¬q421 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z 6 :=
  cut r 3 2 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_7_up (r : Model) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 7 u :=
  cut r 2 3 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z 7 :=
  cut r 3 2 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_8_up (r : Model) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 8 u :=
  cut r 2 3 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z 8 :=
  cut r 3 2 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_9_up (r : Model) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 9 u :=
  cut r 2 3 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 z 9 :=
  cut r 3 2 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) (b4 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 10 u :=
  cut r 2 3 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) (b4 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 z 10 :=
  cut r 3 2 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_4_5_up (r : Model) (u : Fin 11) (b0 : ¬q686 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q689 r) (b4 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 5 u :=
  cut r 2 4 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_5p (r : Model) (z : Fin 11) (b0 : ¬q439 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q442 r) (b4 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z 5 :=
  cut r 4 2 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_6_up (r : Model) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q689 r) (b4 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 6 u :=
  cut r 2 4 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_6p (r : Model) (z : Fin 11) (b0 : ¬q438 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q442 r) (b4 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z 6 :=
  cut r 4 2 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_up (r : Model) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q688 r) (b3 : ¬q689 r) (b4 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 7 u :=
  cut r 2 4 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q441 r) (b3 : ¬q442 r) (b4 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z 7 :=
  cut r 4 2 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q689 r) (b4 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 8 u :=
  cut r 2 4 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q442 r) (b4 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z 8 :=
  cut r 4 2 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q688 r) (b4 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 9 u :=
  cut r 2 4 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q441 r) (b4 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 z 9 :=
  cut r 4 2 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q688 r) (b4 : ¬q689 r) : ¬Clash r.a r.g r.d 2 4 10 u :=
  cut r 2 4 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_2_z_10p (r : Model) (z : Fin 11) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q441 r) (b4 : ¬q442 r) : ¬Clash r.a r.g r.d 4 2 z 10 :=
  cut r 4 2 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_5_6_up (r : Model) (u : Fin 11) (b0 : ¬q808 r) (b1 : ¬q809 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 6 u :=
  cut r 2 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_6p (r : Model) (z : Fin 11) (b0 : ¬q453 r) (b1 : ¬q454 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 z 6 :=
  cut r 5 2 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_7_up (r : Model) (u : Fin 11) (b0 : ¬q807 r) (b1 : ¬q809 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 7 u :=
  cut r 2 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q452 r) (b1 : ¬q454 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 z 7 :=
  cut r 5 2 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_8_up (r : Model) (u : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 8 u :=
  cut r 2 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 z 8 :=
  cut r 5 2 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 9 u :=
  cut r 2 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_z_9p (r : Model) (z : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 z 9 :=
  cut r 5 2 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_5_up (r : Model) (u : Fin 11) (b0 : ¬q917 r) (b1 : ¬q918 r) (b2 : ¬q919 r) (b3 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 5 u :=
  cut r 2 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_6p (r : Model) (z : Fin 11) (b0 : ¬q808 r) (b1 : ¬q809 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 z 6 :=
  cut r 2 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_z_6p (r : Model) (z : Fin 11) (b0 : ¬q778 r) (b1 : ¬q781 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 z 6 :=
  cut r 0 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_6_up (r : Model) (u : Fin 11) (b0 : ¬q453 r) (b1 : ¬q454 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 6 u :=
  cut r 5 2 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_6_up (r : Model) (u : Fin 11) (b0 : ¬q157 r) (b1 : ¬q159 r) (b2 : ¬q161 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 6 u :=
  cut r 5 0 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_6_7_up (r : Model) (u : Fin 11) (b0 : ¬q916 r) (b1 : ¬q918 r) (b2 : ¬q919 r) (b3 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 7 u :=
  cut r 2 6 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_z_7p (r : Model) (z : Fin 11) (b0 : ¬q466 r) (b1 : ¬q467 r) (b2 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 z 7 :=
  cut r 6 2 z 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_7p (r : Model) (z : Fin 11) (b0 : ¬q807 r) (b1 : ¬q809 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 z 7 :=
  cut r 2 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_z_7p (r : Model) (z : Fin 11) (b0 : ¬q775 r) (b1 : ¬q781 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 z 7 :=
  cut r 0 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_7_up (r : Model) (u : Fin 11) (b0 : ¬q452 r) (b1 : ¬q454 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 7 u :=
  cut r 5 2 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_7_up (r : Model) (u : Fin 11) (b0 : ¬q155 r) (b1 : ¬q159 r) (b2 : ¬q161 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 7 u :=
  cut r 5 0 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_6_z_7p (r : Model) (z : Fin 11) (b0 : ¬q916 r) (b1 : ¬q918 r) (b2 : ¬q919 r) (b3 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 z 7 :=
  cut r 2 6 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_z_7p (r : Model) (z : Fin 11) (b0 : ¬q886 r) (b1 : ¬q892 r) (b2 : ¬q895 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 z 7 :=
  cut r 0 6 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_7_up (r : Model) (u : Fin 11) (b0 : ¬q466 r) (b1 : ¬q467 r) (b2 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 7 u :=
  cut r 6 2 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_7_up (r : Model) (u : Fin 11) (b0 : ¬q179 r) (b1 : ¬q181 r) (b2 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 7 u :=
  cut r 6 0 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_7_8_up (r : Model) (u : Fin 11) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1017 r) (b3 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 8 u :=
  cut r 2 7 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_2_z_8p (r : Model) (z : Fin 11) (b0 : ¬q478 r) (b1 : ¬q479 r) : ¬Clash r.a r.g r.d 7 2 z 8 :=
  cut r 7 2 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_8p (r : Model) (z : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q810 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 z 8 :=
  cut r 2 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_z_8p (r : Model) (z : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q784 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 z 8 :=
  cut r 0 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_8_up (r : Model) (u : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q455 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 8 u :=
  cut r 5 2 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q161 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 8 u :=
  cut r 5 0 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_6_z_8p (r : Model) (z : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q895 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 z 8 :=
  cut r 0 6 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q177 r) (b1 : ¬q181 r) (b2 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 8 u :=
  cut r 6 0 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_7_z_8p (r : Model) (z : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q995 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 z 8 :=
  cut r 0 7 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q198 r) (b1 : ¬q200 r) : ¬Clash r.a r.g r.d 7 0 8 u :=
  cut r 7 0 8 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_6_z_9p (r : Model) (z : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q892 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 z 9 :=
  cut r 0 6 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q177 r) (b1 : ¬q179 r) (b2 : ¬q183 r) : ¬Clash r.a r.g r.d 6 0 9 u :=
  cut r 6 0 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_7_z_9p (r : Model) (z : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q992 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 z 9 :=
  cut r 0 7 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q196 r) (b1 : ¬q200 r) : ¬Clash r.a r.g r.d 7 0 9 u :=
  cut r 7 0 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1081 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 z 9 :=
  cut r 0 8 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q214 r) : ¬Clash r.a r.g r.d 8 0 9 u :=
  cut r 8 0 9 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q886 r) (b1 : ¬q889 r) (b2 : ¬q892 r) (b3 : ¬q895 r) : ¬Clash r.a r.g r.d 0 6 z 10 :=
  cut r 0 6 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q177 r) (b1 : ¬q179 r) (b2 : ¬q181 r) : ¬Clash r.a r.g r.d 6 0 10 u :=
  cut r 6 0 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q987 r) (b1 : ¬q989 r) (b2 : ¬q992 r) (b3 : ¬q995 r) : ¬Clash r.a r.g r.d 0 7 z 10 :=
  cut r 0 7 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q196 r) (b1 : ¬q198 r) : ¬Clash r.a r.g r.d 7 0 10 u :=
  cut r 7 0 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1081 r) (b3 : ¬q1084 r) : ¬Clash r.a r.g r.d 0 8 z 10 :=
  cut r 0 8 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q212 r) : ¬Clash r.a r.g r.d 8 0 10 u :=
  cut r 8 0 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_5_z_8p (r : Model) (z : Fin 11) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q798 r) (b3 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 z 8 :=
  cut r 1 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_8_up (r : Model) (u : Fin 11) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q320 r) (b3 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 8 u :=
  cut r 5 1 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) (b3 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 z 9 :=
  cut r 2 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q797 r) (b3 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 z 9 :=
  cut r 1 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_9_up (r : Model) (u : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) (b3 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 9 u :=
  cut r 5 2 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_9_up (r : Model) (u : Fin 11) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q319 r) (b3 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 9 u :=
  cut r 5 1 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) (b3 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 z 10 :=
  cut r 2 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q795 r) (b1 : ¬q796 r) (b2 : ¬q797 r) (b3 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 z 10 :=
  cut r 1 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_up (r : Model) (u : Fin 11) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) (b3 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 10 u :=
  cut r 5 2 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_1_10_up (r : Model) (u : Fin 11) (b0 : ¬q317 r) (b1 : ¬q318 r) (b2 : ¬q319 r) (b3 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 10 u :=
  cut r 5 1 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_z_6p (r : Model) (z : Fin 11) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q822 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 z 6 :=
  cut r 3 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_6_up (r : Model) (u : Fin 11) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q587 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 6 u :=
  cut r 5 3 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_z_7p (r : Model) (z : Fin 11) (b0 : ¬q819 r) (b1 : ¬q821 r) (b2 : ¬q822 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 z 7 :=
  cut r 3 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_7_up (r : Model) (u : Fin 11) (b0 : ¬q584 r) (b1 : ¬q586 r) (b2 : ¬q587 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 7 u :=
  cut r 5 3 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_z_7p (r : Model) (z : Fin 11) (b0 : ¬q927 r) (b1 : ¬q929 r) (b2 : ¬q930 r) (b3 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 z 7 :=
  cut r 3 6 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_7_up (r : Model) (u : Fin 11) (b0 : ¬q598 r) (b1 : ¬q599 r) (b2 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 7 u :=
  cut r 6 3 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_z_8p (r : Model) (z : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q822 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 z 8 :=
  cut r 3 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_up (r : Model) (u : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q587 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 8 u :=
  cut r 5 3 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_z_8p (r : Model) (z : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q930 r) (b3 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 z 8 :=
  cut r 3 6 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_8_up (r : Model) (u : Fin 11) (b0 : ¬q597 r) (b1 : ¬q599 r) (b2 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 8 u :=
  cut r 6 3 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 z 9 :=
  cut r 3 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_up (r : Model) (u : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 9 u :=
  cut r 5 3 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) (b3 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 z 10 :=
  cut r 3 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) (b3 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 10 u :=
  cut r 5 3 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_z_6p (r : Model) (z : Fin 11) (b0 : ¬q832 r) (b1 : ¬q833 r) (b2 : ¬q834 r) (b3 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 z 6 :=
  cut r 4 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_6_up (r : Model) (u : Fin 11) (b0 : ¬q714 r) (b1 : ¬q715 r) (b2 : ¬q716 r) (b3 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 6 u :=
  cut r 5 4 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_7p (r : Model) (z : Fin 11) (b0 : ¬q831 r) (b1 : ¬q833 r) (b2 : ¬q834 r) (b3 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 z 7 :=
  cut r 4 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_up (r : Model) (u : Fin 11) (b0 : ¬q713 r) (b1 : ¬q715 r) (b2 : ¬q716 r) (b3 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 7 u :=
  cut r 5 4 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_7p (r : Model) (z : Fin 11) (b0 : ¬q938 r) (b1 : ¬q940 r) (b2 : ¬q941 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 z 7 :=
  cut r 4 6 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_7_up (r : Model) (u : Fin 11) (b0 : ¬q727 r) (b1 : ¬q728 r) (b2 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 7 u :=
  cut r 6 4 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_8p (r : Model) (z : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q834 r) (b3 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 z 8 :=
  cut r 4 5 z 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q716 r) (b3 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 8 u :=
  cut r 5 4 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) (b3 : ¬q835 r) : ¬Clash r.a r.g r.d 4 5 z 9 :=
  cut r 4 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q715 r) (b3 : ¬q717 r) : ¬Clash r.a r.g r.d 5 4 9 u :=
  cut r 5 4 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) (b3 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 z 10 :=
  cut r 4 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q715 r) (b3 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 10 u :=
  cut r 5 4 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_0_6_5p (r : Model) (b0 : ¬q76 r) (b1 : ¬q78 r) (b2 : ¬q80 r) (b3 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 6 5 :=
  cut r 2 0 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_5_6p (r : Model) (b0 : ¬q386 r) (b1 : ¬q389 r) (b2 : ¬q392 r) (b3 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 5 6 :=
  cut r 0 2 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_7_5p (r : Model) (b0 : ¬q74 r) (b1 : ¬q78 r) (b2 : ¬q80 r) (b3 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 7 5 :=
  cut r 2 0 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_5_7p (r : Model) (b0 : ¬q383 r) (b1 : ¬q389 r) (b2 : ¬q392 r) (b3 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 5 7 :=
  cut r 0 2 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_5p (r : Model) (b0 : ¬q74 r) (b1 : ¬q76 r) (b2 : ¬q80 r) (b3 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 8 5 :=
  cut r 2 0 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_5_8p (r : Model) (b0 : ¬q383 r) (b1 : ¬q386 r) (b2 : ¬q392 r) (b3 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 5 8 :=
  cut r 0 2 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_5p (r : Model) (b0 : ¬q74 r) (b1 : ¬q76 r) (b2 : ¬q78 r) (b3 : ¬q82 r) : ¬Clash r.a r.g r.d 2 0 9 5 :=
  cut r 2 0 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_5_9p (r : Model) (b0 : ¬q383 r) (b1 : ¬q386 r) (b2 : ¬q389 r) (b3 : ¬q395 r) : ¬Clash r.a r.g r.d 0 2 5 9 :=
  cut r 0 2 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
