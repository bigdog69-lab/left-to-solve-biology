import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut3_8_9_5p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1112 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 9 5 :=
  cut r 3 8 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_10_5p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 10 5 :=
  cut r 3 8 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_6_5p (r : Model) (b0 : ¬q1181 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 6 5 :=
  cut r 3 9 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_z_9p (r : Model) (z : Fin 11) (b0 : ¬q949 r) (b1 : ¬q950 r) (b2 : ¬q952 r) : ¬Clash r.a r.g r.d 5 6 z 9 :=
  cut r 5 6 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_9_up (r : Model) (u : Fin 11) (b0 : ¬q843 r) (b1 : ¬q844 r) (b2 : ¬q846 r) : ¬Clash r.a r.g r.d 6 5 9 u :=
  cut r 6 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_7_5p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 7 5 :=
  cut r 3 9 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_8_5p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1181 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 8 5 :=
  cut r 3 9 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_10_5p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1181 r) (b2 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 10 5 :=
  cut r 3 9 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut3_10_6_5p (r : Model) (b0 : ¬q1235 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 6 5 :=
  cut r 3 10 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_7_5p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 7 5 :=
  cut r 3 10 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_5p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1235 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 8 5 :=
  cut r 3 10 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_5p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 9 5 :=
  cut r 3 10 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_0_5_6p (r : Model) (b0 : ¬q105 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 5 6 :=
  cut r 3 0 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_6_5p (r : Model) (b0 : ¬q521 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 6 5 :=
  cut r 0 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_7_6p (r : Model) (b0 : ¬q101 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 7 6 :=
  cut r 3 0 7 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_6_7p (r : Model) (b0 : ¬q515 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 6 7 :=
  cut r 0 3 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_6p (r : Model) (b0 : ¬q101 r) (b1 : ¬q105 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 8 6 :=
  cut r 3 0 8 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_6_8p (r : Model) (b0 : ¬q515 r) (b1 : ¬q521 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 6 8 :=
  cut r 0 3 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_6p (r : Model) (b0 : ¬q101 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 9 6 :=
  cut r 3 0 9 6
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_6_9p (r : Model) (b0 : ¬q515 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 6 9 :=
  cut r 0 3 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_7_6p (r : Model) (b0 : ¬q286 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 7 6 :=
  cut r 3 1 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_6_7p (r : Model) (b0 : ¬q539 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 6 7 :=
  cut r 1 3 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_5_6p (r : Model) (b0 : ¬q701 r) (b1 : ¬q702 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 5 6 :=
  cut r 3 4 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_5p (r : Model) (b0 : ¬q572 r) (b1 : ¬q573 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 6 5 :=
  cut r 4 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_8_6p (r : Model) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 8 6 :=
  cut r 3 4 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_8p (r : Model) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 6 8 :=
  cut r 4 3 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_6p (r : Model) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 9 6 :=
  cut r 3 4 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_9p (r : Model) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 6 9 :=
  cut r 4 3 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_10_6p (r : Model) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 10 6 :=
  cut r 3 5 10 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_3_6_10p (r : Model) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 6 10 :=
  cut r 5 3 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_7_5_6p (r : Model) (b0 : ¬q1026 r) (b1 : ¬q1027 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 5 6 :=
  cut r 3 7 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_9_6p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1026 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 9 6 :=
  cut r 3 7 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_5_6p (r : Model) (b0 : ¬q1112 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 5 6 :=
  cut r 3 8 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_7_6p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 7 6 :=
  cut r 3 8 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_9_6p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1112 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 9 6 :=
  cut r 3 8 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_10_6p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 10 6 :=
  cut r 3 8 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_5_6p (r : Model) (b0 : ¬q1181 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 5 6 :=
  cut r 3 9 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_7_6p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 7 6 :=
  cut r 3 9 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_8_6p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1181 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 8 6 :=
  cut r 3 9 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_5_6p (r : Model) (b0 : ¬q1235 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 5 6 :=
  cut r 3 10 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_7_6p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 7 6 :=
  cut r 3 10 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_6p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1235 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 8 6 :=
  cut r 3 10 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_6p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 9 6 :=
  cut r 3 10 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_0_5_7p (r : Model) (b0 : ¬q103 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 5 7 :=
  cut r 3 0 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_5p (r : Model) (b0 : ¬q518 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 7 5 :=
  cut r 0 3 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_7p (r : Model) (b0 : ¬q101 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 6 7 :=
  cut r 3 0 6 7
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_6p (r : Model) (b0 : ¬q515 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 7 6 :=
  cut r 0 3 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_7p (r : Model) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 8 7 :=
  cut r 3 0 8 7
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_7_8p (r : Model) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 7 8 :=
  cut r 0 3 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_5_7p (r : Model) (b0 : ¬q700 r) (b1 : ¬q702 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 5 7 :=
  cut r 3 4 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_7_5p (r : Model) (b0 : ¬q571 r) (b1 : ¬q573 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 7 5 :=
  cut r 4 3 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_7p (r : Model) (b0 : ¬q699 r) (b1 : ¬q702 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 6 7 :=
  cut r 3 4 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_7_6p (r : Model) (b0 : ¬q570 r) (b1 : ¬q573 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 7 6 :=
  cut r 4 3 7 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_8_7p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 8 7 :=
  cut r 3 4 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_7_8p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 7 8 :=
  cut r 4 3 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_7p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q702 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 9 7 :=
  cut r 3 4 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_7_9p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q573 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 7 9 :=
  cut r 4 3 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_10_7p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q702 r) (b3 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 10 7 :=
  cut r 3 4 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_3_7_10p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q573 r) (b3 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 7 10 :=
  cut r 4 3 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_5_6_7p (r : Model) (b0 : ¬q821 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 6 7 :=
  cut r 3 5 6 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_7_6p (r : Model) (b0 : ¬q586 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 7 6 :=
  cut r 5 3 7 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_8_7p (r : Model) (b0 : ¬q819 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 8 7 :=
  cut r 3 5 8 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_7_8p (r : Model) (b0 : ¬q584 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 7 8 :=
  cut r 5 3 7 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_7p (r : Model) (b0 : ¬q819 r) (b1 : ¬q821 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 9 7 :=
  cut r 3 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_7_9p (r : Model) (b0 : ¬q584 r) (b1 : ¬q586 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 7 9 :=
  cut r 5 3 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_10_7p (r : Model) (b0 : ¬q819 r) (b1 : ¬q821 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 10 7 :=
  cut r 3 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_3_7_10p (r : Model) (b0 : ¬q584 r) (b1 : ¬q586 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 7 10 :=
  cut r 5 3 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_5_7p (r : Model) (b0 : ¬q929 r) (b1 : ¬q930 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 5 7 :=
  cut r 3 6 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_5_7p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 5 7 :=
  cut r 3 8 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_6_7p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 6 7 :=
  cut r 3 8 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_5_7p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 5 7 :=
  cut r 3 9 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_6_7p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1182 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 6 7 :=
  cut r 3 9 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_8_7p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 8 7 :=
  cut r 3 9 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_10_7p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 10 7 :=
  cut r 3 9 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut3_10_5_7p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 5 7 :=
  cut r 3 10 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_6_7p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1236 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 6 7 :=
  cut r 3 10 6 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_7p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 8 7 :=
  cut r 3 10 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_7p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 9 7 :=
  cut r 3 10 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_0_9_8p (r : Model) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 9 8 :=
  cut r 3 0 9 8
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_8_9p (r : Model) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 8 9 :=
  cut r 0 3 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_5_8p (r : Model) (b0 : ¬q700 r) (b1 : ¬q701 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 5 8 :=
  cut r 3 4 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_5p (r : Model) (b0 : ¬q571 r) (b1 : ¬q572 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 8 5 :=
  cut r 4 3 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_8p (r : Model) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 6 8 :=
  cut r 3 4 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_6p (r : Model) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 8 6 :=
  cut r 4 3 8 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_7_8p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q703 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 7 8 :=
  cut r 3 4 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_7p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q574 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 8 7 :=
  cut r 4 3 8 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_8p (r : Model) (b0 : ¬q820 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 6 8 :=
  cut r 3 5 6 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_6p (r : Model) (b0 : ¬q585 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 8 6 :=
  cut r 5 3 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_8p (r : Model) (b0 : ¬q819 r) (b1 : ¬q822 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 7 8 :=
  cut r 3 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_7p (r : Model) (b0 : ¬q584 r) (b1 : ¬q587 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 8 7 :=
  cut r 5 3 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_8p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 9 8 :=
  cut r 3 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_9p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 8 9 :=
  cut r 5 3 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_10_8p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 10 8 :=
  cut r 3 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_3_8_10p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 8 10 :=
  cut r 5 3 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_5_8p (r : Model) (b0 : ¬q928 r) (b1 : ¬q930 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 5 8 :=
  cut r 3 6 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_7_8p (r : Model) (b0 : ¬q927 r) (b1 : ¬q930 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 7 8 :=
  cut r 3 6 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_8_7p (r : Model) (b0 : ¬q599 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 8 7 :=
  cut r 6 3 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_5_8p (r : Model) (b0 : ¬q1025 r) (b1 : ¬q1027 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 5 8 :=
  cut r 3 7 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_6_8p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1027 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 6 8 :=
  cut r 3 7 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_10_8p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 10 8 :=
  cut r 3 7 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_3_8_10p (r : Model) (b0 : ¬q610 r) : ¬Clash r.a r.g r.d 7 3 8 10 :=
  cut r 7 3 8 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_5_8p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1181 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 5 8 :=
  cut r 3 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_6_8p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1181 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 6 8 :=
  cut r 3 9 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_7_8p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1183 r) : ¬Clash r.a r.g r.d 3 9 7 8 :=
  cut r 3 9 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_10_8p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) : ¬Clash r.a r.g r.d 3 9 10 8 :=
  cut r 3 9 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut3_10_5_8p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1235 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 5 8 :=
  cut r 3 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_6_8p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1235 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 6 8 :=
  cut r 3 10 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_7_8p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1237 r) : ¬Clash r.a r.g r.d 3 10 7 8 :=
  cut r 3 10 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_8p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1235 r) : ¬Clash r.a r.g r.d 3 10 9 8 :=
  cut r 3 10 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_2_7_9p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 7 9 :=
  cut r 3 2 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_9_7p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 9 7 :=
  cut r 2 3 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_5_9p (r : Model) (b0 : ¬q700 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 5 9 :=
  cut r 3 4 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_5p (r : Model) (b0 : ¬q571 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 9 5 :=
  cut r 4 3 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_9p (r : Model) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 6 9 :=
  cut r 3 4 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_6p (r : Model) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 9 6 :=
  cut r 4 3 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_7_9p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q702 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 7 9 :=
  cut r 3 4 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_7p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q573 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 9 7 :=
  cut r 4 3 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_8_9p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 8 9 :=
  cut r 3 4 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_8p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 9 8 :=
  cut r 4 3 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_9p (r : Model) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 6 9 :=
  cut r 3 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_6p (r : Model) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 9 6 :=
  cut r 5 3 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_9p (r : Model) (b0 : ¬q819 r) (b1 : ¬q821 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 7 9 :=
  cut r 3 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_7p (r : Model) (b0 : ¬q584 r) (b1 : ¬q586 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 9 7 :=
  cut r 5 3 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_8_9p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 8 9 :=
  cut r 3 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_8p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 9 8 :=
  cut r 5 3 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_10_9p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) : ¬Clash r.a r.g r.d 3 5 10 9 :=
  cut r 3 5 10 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_3_9_10p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) : ¬Clash r.a r.g r.d 5 3 9 10 :=
  cut r 5 3 9 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_7_9p (r : Model) (b0 : ¬q927 r) (b1 : ¬q929 r) (b2 : ¬q931 r) : ¬Clash r.a r.g r.d 3 6 7 9 :=
  cut r 3 6 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_9_7p (r : Model) (b0 : ¬q598 r) (b1 : ¬q600 r) : ¬Clash r.a r.g r.d 6 3 9 7 :=
  cut r 6 3 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_10_9p (r : Model) (b0 : ¬q927 r) (b1 : ¬q928 r) (b2 : ¬q929 r) : ¬Clash r.a r.g r.d 3 6 10 9 :=
  cut r 3 6 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_3_9_10p (r : Model) (b0 : ¬q597 r) (b1 : ¬q598 r) : ¬Clash r.a r.g r.d 6 3 9 10 :=
  cut r 6 3 9 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_7_5_9p (r : Model) (b0 : ¬q1025 r) (b1 : ¬q1026 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 5 9 :=
  cut r 3 7 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_6_9p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1026 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 6 9 :=
  cut r 3 7 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_8_9p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 8 9 :=
  cut r 3 7 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_3_9_8p (r : Model) (b0 : ¬q611 r) : ¬Clash r.a r.g r.d 7 3 9 8 :=
  cut r 7 3 9 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_10_9p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) : ¬Clash r.a r.g r.d 3 7 10 9 :=
  cut r 3 7 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut7_3_9_10p (r : Model) (b0 : ¬q609 r) : ¬Clash r.a r.g r.d 7 3 9 10 :=
  cut r 7 3 9 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_8_5_9p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1112 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 5 9 :=
  cut r 3 8 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_6_9p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1112 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 6 9 :=
  cut r 3 8 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_7_9p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 7 9 :=
  cut r 3 8 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_10_9p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) : ¬Clash r.a r.g r.d 3 8 10 9 :=
  cut r 3 8 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut8_3_9_10p (r : Model)  : ¬Clash r.a r.g r.d 8 3 9 10 :=
  cut r 8 3 9 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_10_5_9p (r : Model) (b0 : ¬q1234 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 5 9 :=
  cut r 3 10 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_6_9p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1235 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 6 9 :=
  cut r 3 10 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_7_9p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1236 r) : ¬Clash r.a r.g r.d 3 10 7 9 :=
  cut r 3 10 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_9p (r : Model) (b0 : ¬q1233 r) (b1 : ¬q1234 r) (b2 : ¬q1235 r) : ¬Clash r.a r.g r.d 3 10 8 9 :=
  cut r 3 10 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_2_6_10p (r : Model) (b0 : ¬q421 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 6 10 :=
  cut r 3 2 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_3_10_6p (r : Model) (b0 : ¬q553 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 10 6 :=
  cut r 2 3 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_2_7_10p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 7 10 :=
  cut r 3 2 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_3_10_7p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 10 7 :=
  cut r 2 3 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_4_5_10p (r : Model) (b0 : ¬q700 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 5 10 :=
  cut r 3 4 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_5p (r : Model) (b0 : ¬q571 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 10 5 :=
  cut r 4 3 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_4_6_10p (r : Model) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 6 10 :=
  cut r 3 4 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_6p (r : Model) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 10 6 :=
  cut r 4 3 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_4_7_10p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q702 r) (b3 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 7 10 :=
  cut r 3 4 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_7p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q573 r) (b3 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 10 7 :=
  cut r 4 3 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_4_8_10p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 8 10 :=
  cut r 3 4 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_8p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 10 8 :=
  cut r 4 3 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_4_9_10p (r : Model) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q702 r) : ¬Clash r.a r.g r.d 3 4 9 10 :=
  cut r 3 4 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_9p (r : Model) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q573 r) : ¬Clash r.a r.g r.d 4 3 10 9 :=
  cut r 4 3 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_6_10p (r : Model) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 6 10 :=
  cut r 3 5 6 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_6p (r : Model) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 10 6 :=
  cut r 5 3 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_7_10p (r : Model) (b0 : ¬q819 r) (b1 : ¬q821 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 7 10 :=
  cut r 3 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_7p (r : Model) (b0 : ¬q584 r) (b1 : ¬q586 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 10 7 :=
  cut r 5 3 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_8_10p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q822 r) : ¬Clash r.a r.g r.d 3 5 8 10 :=
  cut r 3 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_8p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q587 r) : ¬Clash r.a r.g r.d 5 3 10 8 :=
  cut r 5 3 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_9_10p (r : Model) (b0 : ¬q819 r) (b1 : ¬q820 r) (b2 : ¬q821 r) : ¬Clash r.a r.g r.d 3 5 9 10 :=
  cut r 3 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_9p (r : Model) (b0 : ¬q584 r) (b1 : ¬q585 r) (b2 : ¬q586 r) : ¬Clash r.a r.g r.d 5 3 10 9 :=
  cut r 5 3 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_6_5_10p (r : Model) (b0 : ¬q928 r) (b1 : ¬q929 r) (b2 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 5 10 :=
  cut r 3 6 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_7_10p (r : Model) (b0 : ¬q927 r) (b1 : ¬q929 r) (b2 : ¬q930 r) : ¬Clash r.a r.g r.d 3 6 7 10 :=
  cut r 3 6 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_3_10_7p (r : Model) (b0 : ¬q598 r) (b1 : ¬q599 r) : ¬Clash r.a r.g r.d 6 3 10 7 :=
  cut r 6 3 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_5_10p (r : Model) (b0 : ¬q1025 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 5 10 :=
  cut r 3 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_7_6_10p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 6 10 :=
  cut r 3 7 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_7_9_10p (r : Model) (b0 : ¬q1024 r) (b1 : ¬q1025 r) (b2 : ¬q1026 r) : ¬Clash r.a r.g r.d 3 7 9 10 :=
  cut r 3 7 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut7_3_10_9p (r : Model) (b0 : ¬q609 r) : ¬Clash r.a r.g r.d 7 3 10 9 :=
  cut r 7 3 10 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_8_5_10p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 5 10 :=
  cut r 3 8 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_8_6_10p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1112 r) (b2 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 6 10 :=
  cut r 3 8 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_8_7_10p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1113 r) : ¬Clash r.a r.g r.d 3 8 7 10 :=
  cut r 3 8 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_8_9_10p (r : Model) (b0 : ¬q1110 r) (b1 : ¬q1111 r) (b2 : ¬q1112 r) : ¬Clash r.a r.g r.d 3 8 9 10 :=
  cut r 3 8 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut8_3_10_9p (r : Model)  : ¬Clash r.a r.g r.d 8 3 10 9 :=
  cut r 8 3 10 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_9_5_10p (r : Model) (b0 : ¬q1180 r) (b1 : ¬q1181 r) (b2 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 5 10 :=
  cut r 3 9 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_6_10p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1181 r) (b2 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 6 10 :=
  cut r 3 9 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_7_10p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1182 r) : ¬Clash r.a r.g r.d 3 9 7 10 :=
  cut r 3 9 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_8_10p (r : Model) (b0 : ¬q1179 r) (b1 : ¬q1180 r) (b2 : ¬q1181 r) : ¬Clash r.a r.g r.d 3 9 8 10 :=
  cut r 3 9 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut4_0_5_up (r : Model) (u : Fin 11) (b0 : ¬q132 r) (b1 : ¬q134 r) (b2 : ¬q136 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 5 u :=
  cut r 4 0 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_5_up (r : Model) (u : Fin 11) (b0 : ¬q304 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q307 r) (b4 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 5 u :=
  cut r 4 1 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_5p (r : Model) (z : Fin 11) (b0 : ¬q650 r) (b1 : ¬q653 r) (b2 : ¬q656 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 z 5 :=
  cut r 0 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_5p (r : Model) (z : Fin 11) (b0 : ¬q672 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q675 r) (b4 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 z 5 :=
  cut r 1 4 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_up (r : Model) (u : Fin 11) (b0 : ¬q130 r) (b1 : ¬q134 r) (b2 : ¬q136 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 6 u :=
  cut r 4 0 6 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_6_up (r : Model) (u : Fin 11) (b0 : ¬q303 r) (b1 : ¬q305 r) (b2 : ¬q306 r) (b3 : ¬q307 r) (b4 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 6 u :=
  cut r 4 1 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_6p (r : Model) (z : Fin 11) (b0 : ¬q647 r) (b1 : ¬q653 r) (b2 : ¬q656 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 z 6 :=
  cut r 0 4 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_6p (r : Model) (z : Fin 11) (b0 : ¬q671 r) (b1 : ¬q673 r) (b2 : ¬q674 r) (b3 : ¬q675 r) (b4 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 z 6 :=
  cut r 1 4 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_7_up (r : Model) (u : Fin 11) (b0 : ¬q130 r) (b1 : ¬q132 r) (b2 : ¬q136 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 7 u :=
  cut r 4 0 7 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q306 r) (b3 : ¬q307 r) (b4 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 7 u :=
  cut r 4 1 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_7p (r : Model) (z : Fin 11) (b0 : ¬q647 r) (b1 : ¬q650 r) (b2 : ¬q656 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 z 7 :=
  cut r 0 4 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_7p (r : Model) (z : Fin 11) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q674 r) (b3 : ¬q675 r) (b4 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 z 7 :=
  cut r 1 4 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q130 r) (b1 : ¬q132 r) (b2 : ¬q134 r) (b3 : ¬q138 r) (b4 : ¬q140 r) : ¬Clash r.a r.g r.d 4 0 8 u :=
  cut r 4 0 8 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_1_8_up (r : Model) (u : Fin 11) (b0 : ¬q303 r) (b1 : ¬q304 r) (b2 : ¬q305 r) (b3 : ¬q307 r) (b4 : ¬q308 r) : ¬Clash r.a r.g r.d 4 1 8 u :=
  cut r 4 1 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_z_8p (r : Model) (z : Fin 11) (b0 : ¬q647 r) (b1 : ¬q650 r) (b2 : ¬q653 r) (b3 : ¬q659 r) (b4 : ¬q662 r) : ¬Clash r.a r.g r.d 0 4 z 8 :=
  cut r 0 4 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_z_8p (r : Model) (z : Fin 11) (b0 : ¬q671 r) (b1 : ¬q672 r) (b2 : ¬q673 r) (b3 : ¬q675 r) (b4 : ¬q676 r) : ¬Clash r.a r.g r.d 1 4 z 8 :=
  cut r 1 4 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
