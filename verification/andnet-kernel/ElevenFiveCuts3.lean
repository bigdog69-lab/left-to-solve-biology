import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut7_3_9_up (r : Model) (u : Fin 11) (b0 : ¬q609 r) (b1 : ¬q611 r) : ¬Clash r.a r.g r.d 7 3 9 u :=
  cut r 7 3 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) (b3 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 z 9 :=
  cut r 3 8 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_3_9_up (r : Model) (u : Fin 11) (b0 : ¬q621 r) : ¬Clash r.a r.g r.d 8 3 9 u :=
  cut r 8 3 9 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) (b3 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 z 10 :=
  cut r 3 6 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q597 r) (b1 : ¬q598 r) (b2 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 10 u :=
  cut r 6 3 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) (b3 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 z 10 :=
  cut r 3 7 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q609 r) (b1 : ¬q610 r) : ¬Clash r.a r.g r.d 7 3 10 u :=
  cut r 7 3 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) (b3 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 z 10 :=
  cut r 3 8 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_3_10_up (r : Model) (u : Fin 11) (b0 : ¬q620 r) : ¬Clash r.a r.g r.d 8 3 10 u :=
  cut r 8 3 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) (b3 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 z 10 :=
  cut r 3 9 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_3_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 3 10 u :=
  cut r 9 3 10 u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1036 r) (b2 : ¬q1037 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 z 6 :=
  cut r 4 7 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_8p (r : Model) (z : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q941 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 z 8 :=
  cut r 4 6 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q726 r) (b1 : ¬q728 r) (b2 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 8 u :=
  cut r 6 4 8 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_z_8p (r : Model) (z : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1037 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 z 8 :=
  cut r 4 7 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q739 r) (b1 : ¬q740 r) : ¬Clash r.a r.g r.d 7 4 8 u :=
  cut r 7 4 8 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_9p (r : Model) (z : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q940 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 z 9 :=
  cut r 4 6 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q726 r) (b1 : ¬q727 r) (b2 : ¬q729 r) : ¬Clash r.a r.g r.d 6 4 9 u :=
  cut r 6 4 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1036 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 z 9 :=
  cut r 4 7 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q738 r) (b1 : ¬q740 r) : ¬Clash r.a r.g r.d 7 4 9 u :=
  cut r 7 4 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1119 r) (b1 : ¬q1120 r) (b2 : ¬q1121 r) (b3 : ¬q1123 r) : ¬Clash r.a r.g r.d 4 8 z 9 :=
  cut r 4 8 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q750 r) : ¬Clash r.a r.g r.d 8 4 9 u :=
  cut r 8 4 9 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q938 r) (b1 : ¬q939 r) (b2 : ¬q940 r) (b3 : ¬q941 r) : ¬Clash r.a r.g r.d 4 6 z 10 :=
  cut r 4 6 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q726 r) (b1 : ¬q727 r) (b2 : ¬q728 r) : ¬Clash r.a r.g r.d 6 4 10 u :=
  cut r 6 4 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1035 r) (b2 : ¬q1036 r) (b3 : ¬q1037 r) : ¬Clash r.a r.g r.d 4 7 z 10 :=
  cut r 4 7 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q738 r) (b1 : ¬q739 r) : ¬Clash r.a r.g r.d 7 4 10 u :=
  cut r 7 4 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1119 r) (b1 : ¬q1120 r) (b2 : ¬q1121 r) (b3 : ¬q1122 r) : ¬Clash r.a r.g r.d 4 8 z 10 :=
  cut r 4 8 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q749 r) : ¬Clash r.a r.g r.d 8 4 10 u :=
  cut r 8 4 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_9_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1186 r) (b1 : ¬q1187 r) (b2 : ¬q1188 r) (b3 : ¬q1189 r) : ¬Clash r.a r.g r.d 4 9 z 10 :=
  cut r 4 9 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_4_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 4 10 u :=
  cut r 9 4 10 u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_6_5p (r : Model) (b0 : ¬q38 r) (b1 : ¬q43 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 6 5 :=
  cut r 1 0 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_5_6p (r : Model) (b0 : ¬q248 r) (b1 : ¬q251 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 5 6 :=
  cut r 0 1 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_5_up (r : Model) (u : Fin 11) (b0 : ¬q889 r) (b1 : ¬q892 r) (b2 : ¬q895 r) (b3 : ¬q898 r) : ¬Clash r.a r.g r.d 0 6 5 u :=
  cut r 0 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_7_5p (r : Model) (b0 : ¬q33 r) (b1 : ¬q43 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 7 5 :=
  cut r 1 0 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_5_7p (r : Model) (b0 : ¬q245 r) (b1 : ¬q251 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 5 7 :=
  cut r 0 1 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_5_up (r : Model) (u : Fin 11) (b0 : ¬q989 r) (b1 : ¬q992 r) (b2 : ¬q995 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 5 u :=
  cut r 0 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_8_5p (r : Model) (b0 : ¬q33 r) (b1 : ¬q38 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 8 5 :=
  cut r 1 0 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_5_8p (r : Model) (b0 : ¬q245 r) (b1 : ¬q248 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 5 8 :=
  cut r 0 1 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_5_up (r : Model) (u : Fin 11) (b0 : ¬q1079 r) (b1 : ¬q1081 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 5 u :=
  cut r 0 8 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_5p (r : Model) (b0 : ¬q33 r) (b1 : ¬q38 r) (b2 : ¬q43 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 9 5 :=
  cut r 1 0 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_5_9p (r : Model) (b0 : ¬q245 r) (b1 : ¬q248 r) (b2 : ¬q251 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 5 9 :=
  cut r 0 1 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_5_up (r : Model) (u : Fin 11) (b0 : ¬q1155 r) (b1 : ¬q1157 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 5 u :=
  cut r 0 9 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_10_5p (r : Model) (b0 : ¬q33 r) (b1 : ¬q38 r) (b2 : ¬q43 r) (b3 : ¬q48 r) : ¬Clash r.a r.g r.d 1 0 10 5 :=
  cut r 1 0 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_5_10p (r : Model) (b0 : ¬q245 r) (b1 : ¬q248 r) (b2 : ¬q251 r) (b3 : ¬q254 r) : ¬Clash r.a r.g r.d 0 1 5 10 :=
  cut r 0 1 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_5_up (r : Model) (u : Fin 11) (b0 : ¬q1213 r) (b1 : ¬q1215 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 5 u :=
  cut r 0 10 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_7_5p (r : Model) (b0 : ¬q405 r) (b1 : ¬q407 r) (b2 : ¬q408 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 7 5 :=
  cut r 1 2 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_5_7p (r : Model) (b0 : ¬q270 r) (b1 : ¬q272 r) (b2 : ¬q273 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 5 7 :=
  cut r 2 1 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_5_up (r : Model) (u : Fin 11) (b0 : ¬q1015 r) (b1 : ¬q1016 r) (b2 : ¬q1017 r) (b3 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 5 u :=
  cut r 2 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_8_5p (r : Model) (b0 : ¬q405 r) (b1 : ¬q406 r) (b2 : ¬q408 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 8 5 :=
  cut r 1 2 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_5_8p (r : Model) (b0 : ¬q270 r) (b1 : ¬q271 r) (b2 : ¬q273 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 5 8 :=
  cut r 2 1 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_9_5p (r : Model) (b0 : ¬q405 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 9 5 :=
  cut r 1 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_5_9p (r : Model) (b0 : ¬q270 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 5 9 :=
  cut r 2 1 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_10_5p (r : Model) (b0 : ¬q405 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 10 5 :=
  cut r 1 2 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_5_10p (r : Model) (b0 : ¬q270 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 5 10 :=
  cut r 2 1 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_6_5p (r : Model) (b0 : ¬q541 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 6 5 :=
  cut r 1 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_5_6p (r : Model) (b0 : ¬q288 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 5 6 :=
  cut r 3 1 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_5_up (r : Model) (u : Fin 11) (b0 : ¬q928 r) (b1 : ¬q929 r) (b2 : ¬q930 r) (b3 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 5 u :=
  cut r 3 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_7_5p (r : Model) (b0 : ¬q540 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 7 5 :=
  cut r 1 3 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_5_7p (r : Model) (b0 : ¬q287 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 5 7 :=
  cut r 3 1 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_5_up (r : Model) (u : Fin 11) (b0 : ¬q1025 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) (b3 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 5 u :=
  cut r 3 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_8_5p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 8 5 :=
  cut r 1 3 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_5_8p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 5 8 :=
  cut r 3 1 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_9_5p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 9 5 :=
  cut r 1 3 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_5_9p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 5 9 :=
  cut r 3 1 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_10_5p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 10 5 :=
  cut r 1 3 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_5_10p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 5 10 :=
  cut r 3 1 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_6_5p (r : Model) (b0 : ¬q673 r) (b1 : ¬q674 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 6 5 :=
  cut r 1 4 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_5_6p (r : Model) (b0 : ¬q305 r) (b1 : ¬q306 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 5 6 :=
  cut r 4 1 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_5_up (r : Model) (u : Fin 11) (b0 : ¬q939 r) (b1 : ¬q940 r) (b2 : ¬q941 r) (b3 : ¬q942 r) : ¬Clash r.a r.g r.d 4 6 5 u :=
  cut r 4 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_5p (r : Model) (b0 : ¬q672 r) (b1 : ¬q674 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 7 5 :=
  cut r 1 4 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_5_7p (r : Model) (b0 : ¬q304 r) (b1 : ¬q306 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 5 7 :=
  cut r 4 1 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_5_up (r : Model) (u : Fin 11) (b0 : ¬q1035 r) (b1 : ¬q1036 r) (b2 : ¬q1037 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 5 u :=
  cut r 4 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_8_5p (r : Model) (b0 : ¬q672 r) (b1 : ¬q673 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 8 5 :=
  cut r 1 4 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_5_8p (r : Model) (b0 : ¬q304 r) (b1 : ¬q305 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 5 8 :=
  cut r 4 1 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_5p (r : Model) (b0 : ¬q672 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 9 5 :=
  cut r 1 4 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_5_9p (r : Model) (b0 : ¬q304 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 5 9 :=
  cut r 4 1 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_10_5p (r : Model) (b0 : ¬q672 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 10 5 :=
  cut r 1 4 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_1_5_10p (r : Model) (b0 : ¬q304 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 5 10 :=
  cut r 4 1 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_6_7_5p (r : Model) (b0 : ¬q907 r) (b1 : ¬q908 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 7 5 :=
  cut r 1 6 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_6p (r : Model) (z : Fin 11) (b0 : ¬q1045 r) (b1 : ¬q1046 r) (b2 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 z 6 :=
  cut r 5 7 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_8_5p (r : Model) (b0 : ¬q906 r) (b1 : ¬q908 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 8 5 :=
  cut r 1 6 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_9_5p (r : Model) (b0 : ¬q906 r) (b1 : ¬q907 r) (b2 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 9 5 :=
  cut r 1 6 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_10_5p (r : Model) (b0 : ¬q906 r) (b1 : ¬q907 r) (b2 : ¬q908 r) : ¬Clash r.a r.g r.d 1 6 10 5 :=
  cut r 1 6 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_7_8_5p (r : Model) (b0 : ¬q1005 r) (b1 : ¬q1007 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 8 5 :=
  cut r 1 7 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_9_5p (r : Model) (b0 : ¬q1005 r) (b1 : ¬q1006 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 9 5 :=
  cut r 1 7 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_10_5p (r : Model) (b0 : ¬q1005 r) (b1 : ¬q1006 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 10 5 :=
  cut r 1 7 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_8_9_5p (r : Model) (b0 : ¬q1093 r) (b1 : ¬q1094 r) (b2 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 9 5 :=
  cut r 1 8 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_10_5p (r : Model) (b0 : ¬q1093 r) (b1 : ¬q1094 r) (b2 : ¬q1095 r) : ¬Clash r.a r.g r.d 1 8 10 5 :=
  cut r 1 8 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_9_7_5p (r : Model) (b0 : ¬q1166 r) (b1 : ¬q1168 r) (b2 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 7 5 :=
  cut r 1 9 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1044 r) (b1 : ¬q1045 r) (b2 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 z 9 :=
  cut r 5 7 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q854 r) (b1 : ¬q856 r) : ¬Clash r.a r.g r.d 7 5 9 u :=
  cut r 7 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_8_5p (r : Model) (b0 : ¬q1166 r) (b1 : ¬q1167 r) (b2 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 8 5 :=
  cut r 1 9 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1129 r) (b2 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 z 9 :=
  cut r 5 8 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q865 r) : ¬Clash r.a r.g r.d 8 5 9 u :=
  cut r 8 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_10_5p (r : Model) (b0 : ¬q1166 r) (b1 : ¬q1167 r) (b2 : ¬q1168 r) : ¬Clash r.a r.g r.d 1 9 10 5 :=
  cut r 1 9 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_6_5p (r : Model) (b0 : ¬q1223 r) (b1 : ¬q1224 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 6 5 :=
  cut r 1 10 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_6_z_10p (r : Model) (z : Fin 11) (b0 : ¬q949 r) (b1 : ¬q950 r) (b2 : ¬q951 r) : ¬Clash r.a r.g r.d 5 6 z 10 :=
  cut r 5 6 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q843 r) (b1 : ¬q844 r) (b2 : ¬q845 r) : ¬Clash r.a r.g r.d 6 5 10 u :=
  cut r 6 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_7_5p (r : Model) (b0 : ¬q1222 r) (b1 : ¬q1224 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 7 5 :=
  cut r 1 10 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1044 r) (b1 : ¬q1045 r) (b2 : ¬q1046 r) : ¬Clash r.a r.g r.d 5 7 z 10 :=
  cut r 5 7 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q854 r) (b1 : ¬q855 r) : ¬Clash r.a r.g r.d 7 5 10 u :=
  cut r 7 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_8_5p (r : Model) (b0 : ¬q1222 r) (b1 : ¬q1223 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 8 5 :=
  cut r 1 10 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1129 r) (b2 : ¬q1130 r) : ¬Clash r.a r.g r.d 5 8 z 10 :=
  cut r 5 8 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q864 r) : ¬Clash r.a r.g r.d 8 5 10 u :=
  cut r 8 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_9_5p (r : Model) (b0 : ¬q1222 r) (b1 : ¬q1223 r) (b2 : ¬q1224 r) : ¬Clash r.a r.g r.d 1 10 9 5 :=
  cut r 1 10 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_9_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1193 r) (b1 : ¬q1194 r) (b2 : ¬q1195 r) : ¬Clash r.a r.g r.d 5 9 z 10 :=
  cut r 5 9 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_5_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 5 10 u :=
  cut r 9 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 9 (by decide) hz)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_7_6p (r : Model) (b0 : ¬q28 r) (b1 : ¬q43 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 7 6 :=
  cut r 1 0 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_6_7p (r : Model) (b0 : ¬q242 r) (b1 : ¬q251 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 6 7 :=
  cut r 0 1 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_6_up (r : Model) (u : Fin 11) (b0 : ¬q987 r) (b1 : ¬q992 r) (b2 : ¬q995 r) (b3 : ¬q998 r) : ¬Clash r.a r.g r.d 0 7 6 u :=
  cut r 0 7 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_8_6p (r : Model) (b0 : ¬q28 r) (b1 : ¬q38 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 8 6 :=
  cut r 1 0 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_6_8p (r : Model) (b0 : ¬q242 r) (b1 : ¬q248 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 6 8 :=
  cut r 0 1 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_6_up (r : Model) (u : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1081 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 6 u :=
  cut r 0 8 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_6p (r : Model) (b0 : ¬q28 r) (b1 : ¬q38 r) (b2 : ¬q43 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 9 6 :=
  cut r 1 0 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_6_9p (r : Model) (b0 : ¬q242 r) (b1 : ¬q248 r) (b2 : ¬q251 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 6 9 :=
  cut r 0 1 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_6_up (r : Model) (u : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1157 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 6 u :=
  cut r 0 9 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_10_6p (r : Model) (b0 : ¬q28 r) (b1 : ¬q38 r) (b2 : ¬q43 r) (b3 : ¬q48 r) : ¬Clash r.a r.g r.d 1 0 10 6 :=
  cut r 1 0 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_6_10p (r : Model) (b0 : ¬q242 r) (b1 : ¬q248 r) (b2 : ¬q251 r) (b3 : ¬q254 r) : ¬Clash r.a r.g r.d 0 1 6 10 :=
  cut r 0 1 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_6_up (r : Model) (u : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1215 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 6 u :=
  cut r 0 10 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_8_6p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q408 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 8 6 :=
  cut r 1 2 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_6_8p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q273 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 6 8 :=
  cut r 2 1 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_6_up (r : Model) (u : Fin 11) (b0 : ¬q1101 r) (b1 : ¬q1103 r) (b2 : ¬q1104 r) (b3 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 6 u :=
  cut r 2 8 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_9_6p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 9 6 :=
  cut r 1 2 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_6_9p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 6 9 :=
  cut r 2 1 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_10_6p (r : Model) (b0 : ¬q404 r) (b1 : ¬q406 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 10 6 :=
  cut r 1 2 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_6_10p (r : Model) (b0 : ¬q269 r) (b1 : ¬q271 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 6 10 :=
  cut r 2 1 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_7_6p (r : Model) (b0 : ¬q539 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 7 6 :=
  cut r 1 3 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_6_7p (r : Model) (b0 : ¬q286 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 6 7 :=
  cut r 3 1 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_6_up (r : Model) (u : Fin 11) (b0 : ¬q1024 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) (b3 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 6 u :=
  cut r 3 7 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_8_6p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 8 6 :=
  cut r 1 3 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_6_8p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 6 8 :=
  cut r 3 1 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_9_6p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 9 6 :=
  cut r 1 3 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_6_9p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 6 9 :=
  cut r 3 1 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_10_6p (r : Model) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 10 6 :=
  cut r 1 3 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_6_10p (r : Model) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 6 10 :=
  cut r 3 1 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_7_6p (r : Model) (b0 : ¬q671 r) (b1 : ¬q674 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 7 6 :=
  cut r 1 4 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_6_7p (r : Model) (b0 : ¬q303 r) (b1 : ¬q306 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 6 7 :=
  cut r 4 1 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_6_up (r : Model) (u : Fin 11) (b0 : ¬q1034 r) (b1 : ¬q1036 r) (b2 : ¬q1037 r) (b3 : ¬q1038 r) : ¬Clash r.a r.g r.d 4 7 6 u :=
  cut r 4 7 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_8_6p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 8 6 :=
  cut r 1 4 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_6_8p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 6 8 :=
  cut r 4 1 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_6p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 9 6 :=
  cut r 1 4 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_6_9p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 6 9 :=
  cut r 4 1 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_10_6p (r : Model) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 10 6 :=
  cut r 1 4 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_1_6_10p (r : Model) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 6 10 :=
  cut r 4 1 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_7_6p (r : Model) (b0 : ¬q797 r) (b1 : ¬q798 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 7 6 :=
  cut r 1 5 7 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_6_7p (r : Model) (b0 : ¬q319 r) (b1 : ¬q320 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 6 7 :=
  cut r 5 1 6 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_6_up (r : Model) (u : Fin 11) (b0 : ¬q1045 r) (b1 : ¬q1046 r) (b2 : ¬q1047 r) : ¬Clash r.a r.g r.d 5 7 6 u :=
  cut r 5 7 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_8_6p (r : Model) (b0 : ¬q796 r) (b1 : ¬q798 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 8 6 :=
  cut r 1 5 8 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_6_8p (r : Model) (b0 : ¬q318 r) (b1 : ¬q320 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 6 8 :=
  cut r 5 1 6 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_6_up (r : Model) (u : Fin 11) (b0 : ¬q1129 r) (b1 : ¬q1130 r) (b2 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 6 u :=
  cut r 5 8 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_9_6p (r : Model) (b0 : ¬q796 r) (b1 : ¬q797 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 9 6 :=
  cut r 1 5 9 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_6_9p (r : Model) (b0 : ¬q318 r) (b1 : ¬q319 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 6 9 :=
  cut r 5 1 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_10_6p (r : Model) (b0 : ¬q796 r) (b1 : ¬q797 r) (b2 : ¬q798 r) : ¬Clash r.a r.g r.d 1 5 10 6 :=
  cut r 1 5 10 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_1_6_10p (r : Model) (b0 : ¬q318 r) (b1 : ¬q319 r) (b2 : ¬q320 r) : ¬Clash r.a r.g r.d 5 1 6 10 :=
  cut r 5 1 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_7_8_6p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1007 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 8 6 :=
  cut r 1 7 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_9_6p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1006 r) (b2 : ¬q1008 r) : ¬Clash r.a r.g r.d 1 7 9 6 :=
  cut r 1 7 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_10_6p (r : Model) (b0 : ¬q1004 r) (b1 : ¬q1006 r) (b2 : ¬q1007 r) : ¬Clash r.a r.g r.d 1 7 10 6 :=
  cut r 1 7 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_8_9_6p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1094 r) (b2 : ¬q1096 r) : ¬Clash r.a r.g r.d 1 8 9 6 :=
  cut r 1 8 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_10_6p (r : Model) (b0 : ¬q1092 r) (b1 : ¬q1094 r) (b2 : ¬q1095 r) : ¬Clash r.a r.g r.d 1 8 10 6 :=
  cut r 1 8 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_9_8_6p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1167 r) (b2 : ¬q1169 r) : ¬Clash r.a r.g r.d 1 9 8 6 :=
  cut r 1 9 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_8_z_9p (r : Model) (z : Fin 11) (b0 : ¬q1136 r) (b1 : ¬q1138 r) : ¬Clash r.a r.g r.d 6 8 z 9 :=
  cut r 6 8 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut8_6_9_up (r : Model) (u : Fin 11) (b0 : ¬q969 r) : ¬Clash r.a r.g r.d 8 6 9 u :=
  cut r 8 6 9 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_10_6p (r : Model) (b0 : ¬q1165 r) (b1 : ¬q1167 r) (b2 : ¬q1168 r) : ¬Clash r.a r.g r.d 1 9 10 6 :=
  cut r 1 9 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_7_6p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1224 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 7 6 :=
  cut r 1 10 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_7_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1053 r) (b1 : ¬q1054 r) : ¬Clash r.a r.g r.d 6 7 z 10 :=
  cut r 6 7 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q959 r) (b1 : ¬q960 r) : ¬Clash r.a r.g r.d 7 6 10 u :=
  cut r 7 6 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_8_6p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1223 r) (b2 : ¬q1225 r) : ¬Clash r.a r.g r.d 1 10 8 6 :=
  cut r 1 10 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_8_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1136 r) (b1 : ¬q1137 r) : ¬Clash r.a r.g r.d 6 8 z 10 :=
  cut r 6 8 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut8_6_10_up (r : Model) (u : Fin 11) (b0 : ¬q968 r) : ¬Clash r.a r.g r.d 8 6 10 u :=
  cut r 8 6 10 u
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_9_6p (r : Model) (b0 : ¬q1221 r) (b1 : ¬q1223 r) (b2 : ¬q1224 r) : ¬Clash r.a r.g r.d 1 10 9 6 :=
  cut r 1 10 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_9_z_10p (r : Model) (z : Fin 11) (b0 : ¬q1199 r) (b1 : ¬q1200 r) : ¬Clash r.a r.g r.d 6 9 z 10 :=
  cut r 6 9 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut9_6_10_up (r : Model) (u : Fin 11) : ¬Clash r.a r.g r.d 9 6 10 u :=
  cut r 9 6 10 u
    (fun _ _ hz _ => nos r 5 9 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 9 (by decide) hz)
    (fun _ _ hz _ => nos r 8 9 (by decide) hz)
    (fun _ _ hz _ => nos r 9 9 (by decide) hz)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_8_7p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q48 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 8 7 :=
  cut r 1 0 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_7_8p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q254 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 7 8 :=
  cut r 0 1 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_7_up (r : Model) (u : Fin 11) (b0 : ¬q1077 r) (b1 : ¬q1079 r) (b2 : ¬q1084 r) (b3 : ¬q1087 r) : ¬Clash r.a r.g r.d 0 8 7 u :=
  cut r 0 8 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_7p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q43 r) (b3 : ¬q53 r) : ¬Clash r.a r.g r.d 1 0 9 7 :=
  cut r 1 0 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_7_9p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q251 r) (b3 : ¬q257 r) : ¬Clash r.a r.g r.d 0 1 7 9 :=
  cut r 0 1 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_7_up (r : Model) (u : Fin 11) (b0 : ¬q1153 r) (b1 : ¬q1155 r) (b2 : ¬q1159 r) (b3 : ¬q1162 r) : ¬Clash r.a r.g r.d 0 9 7 u :=
  cut r 0 9 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_10_7p (r : Model) (b0 : ¬q28 r) (b1 : ¬q33 r) (b2 : ¬q43 r) (b3 : ¬q48 r) : ¬Clash r.a r.g r.d 1 0 10 7 :=
  cut r 1 0 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_7_10p (r : Model) (b0 : ¬q242 r) (b1 : ¬q245 r) (b2 : ¬q251 r) (b3 : ¬q254 r) : ¬Clash r.a r.g r.d 0 1 7 10 :=
  cut r 0 1 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_10_7_up (r : Model) (u : Fin 11) (b0 : ¬q1211 r) (b1 : ¬q1213 r) (b2 : ¬q1217 r) (b3 : ¬q1219 r) : ¬Clash r.a r.g r.d 0 10 7 u :=
  cut r 0 10 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_9_7p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q407 r) (b3 : ¬q409 r) : ¬Clash r.a r.g r.d 1 2 9 7 :=
  cut r 1 2 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_7_9p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q272 r) (b3 : ¬q274 r) : ¬Clash r.a r.g r.d 2 1 7 9 :=
  cut r 2 1 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_10_7p (r : Model) (b0 : ¬q404 r) (b1 : ¬q405 r) (b2 : ¬q407 r) (b3 : ¬q408 r) : ¬Clash r.a r.g r.d 1 2 10 7 :=
  cut r 1 2 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_7_10p (r : Model) (b0 : ¬q269 r) (b1 : ¬q270 r) (b2 : ¬q272 r) (b3 : ¬q273 r) : ¬Clash r.a r.g r.d 2 1 7 10 :=
  cut r 2 1 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_8_7p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 8 7 :=
  cut r 1 3 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_7_8p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 7 8 :=
  cut r 3 1 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_9_7p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q542 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 9 7 :=
  cut r 1 3 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_7_9p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q289 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 7 9 :=
  cut r 3 1 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_10_7p (r : Model) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q542 r) (b3 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 10 7 :=
  cut r 1 3 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_7_10p (r : Model) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q289 r) (b3 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 7 10 :=
  cut r 3 1 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_8_7p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q675 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 8 7 :=
  cut r 1 4 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_7_8p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q307 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 7 8 :=
  cut r 4 1 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_7p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q674 r) (b3 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 9 7 :=
  cut r 1 4 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_7_9p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q306 r) (b3 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 7 9 :=
  cut r 4 1 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_10_7p (r : Model) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q674 r) (b3 : ¬q675 r) : ¬Clash r.a r.g r.d 1 4 10 7 :=
  cut r 1 4 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_1_7_10p (r : Model) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q306 r) (b3 : ¬q307 r) : ¬Clash r.a r.g r.d 4 1 7 10 :=
  cut r 4 1 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_5_8_7p (r : Model) (b0 : ¬q795 r) (b1 : ¬q798 r) (b2 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 8 7 :=
  cut r 1 5 8 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_7_8p (r : Model) (b0 : ¬q317 r) (b1 : ¬q320 r) (b2 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 7 8 :=
  cut r 5 1 7 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_8_7_up (r : Model) (u : Fin 11) (b0 : ¬q1128 r) (b1 : ¬q1130 r) (b2 : ¬q1131 r) : ¬Clash r.a r.g r.d 5 8 7 u :=
  cut r 5 8 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
