import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut3_9_8_7s (r : Model) (b0 : q7419 r) : ¬Clash r.a r.g r.d 3 9 8 7 :=
  cut r 3 9 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_8_7s (r : Model) (b0 : q7441 r) : ¬Clash r.a r.g r.d 4 9 8 7 :=
  cut r 4 9 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_8_7s (r : Model) (b0 : q7457 r) : ¬Clash r.a r.g r.d 5 9 8 7 :=
  cut r 5 9 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_9_8_7p (r : Model) (b0 : ¬q1201 r) : ¬Clash r.a r.g r.d 6 9 8 7 :=
  cut r 6 9 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_9_10_7s (r : Model) (b0 : q7436 r) : ¬Clash r.a r.g r.d 3 9 10 7 :=
  cut r 3 9 10 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut4_9_10_7s (r : Model) (b0 : q7454 r) : ¬Clash r.a r.g r.d 4 9 10 7 :=
  cut r 4 9 10 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_10_7s (r : Model) (b0 : q7466 r) : ¬Clash r.a r.g r.d 5 9 10 7 :=
  cut r 5 9 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_7_10_us (r : Model) (u : Fin 11) (b0 : q6713 r) : ¬Clash r.a r.g r.d 1 7 10 u :=
  cut r 1 7 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_5_7s (r : Model) (b0 : q7086 r) : ¬Clash r.a r.g r.d 1 10 5 7 :=
  cut r 1 10 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_8_7s (r : Model) (b0 : q7358 r) : ¬Clash r.a r.g r.d 1 10 8 7 :=
  cut r 1 10 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_8_7s (r : Model) (b0 : q7392 r) : ¬Clash r.a r.g r.d 2 10 8 7 :=
  cut r 2 10 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_8_7s (r : Model) (b0 : q7420 r) : ¬Clash r.a r.g r.d 3 10 8 7 :=
  cut r 3 10 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_10_8_7s (r : Model) (b0 : q7442 r) : ¬Clash r.a r.g r.d 4 10 8 7 :=
  cut r 4 10 8 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_5_10s (r : Model) (b0 : q6884 r) : ¬Clash r.a r.g r.d 0 8 5 10 :=
  cut r 0 8 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_8_7s (r : Model) (b0 : q7458 r) : ¬Clash r.a r.g r.d 5 10 8 7 :=
  cut r 5 10 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_7s (r : Model) (b0 : q7428 r) : ¬Clash r.a r.g r.d 3 10 9 7 :=
  cut r 3 10 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_10_9_7s (r : Model) (b0 : q7448 r) : ¬Clash r.a r.g r.d 4 10 9 7 :=
  cut r 4 10 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_1_9_8s (r : Model) (b0 : q7061 r) : ¬Clash r.a r.g r.d 0 1 9 8 :=
  cut r 0 1 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_8_9s (r : Model) (b0 : q7062 r) : ¬Clash r.a r.g r.d 1 0 8 9 :=
  cut r 1 0 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_10_8s (r : Model) (b0 : q7063 r) : ¬Clash r.a r.g r.d 0 1 10 8 :=
  cut r 0 1 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_8_10s (r : Model) (b0 : q7064 r) : ¬Clash r.a r.g r.d 1 0 8 10 :=
  cut r 1 0 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_9_8_6s (r : Model) (b0 : q7227 r) : ¬Clash r.a r.g r.d 1 9 8 6 :=
  cut r 1 9 8 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_2_9_8s (r : Model) (b0 : q7001 r) : ¬Clash r.a r.g r.d 0 2 9 8 :=
  cut r 0 2 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_9s (r : Model) (b0 : q7002 r) : ¬Clash r.a r.g r.d 2 0 8 9 :=
  cut r 2 0 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_10_8s (r : Model) (b0 : q7003 r) : ¬Clash r.a r.g r.d 0 2 10 8 :=
  cut r 0 2 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_0_8_10s (r : Model) (b0 : q7004 r) : ¬Clash r.a r.g r.d 2 0 8 10 :=
  cut r 2 0 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_8_5s (r : Model) (b0 : q7139 r) : ¬Clash r.a r.g r.d 2 9 8 5 :=
  cut r 2 9 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_8_5s (r : Model) (b0 : q7140 r) : ¬Clash r.a r.g r.d 2 10 8 5 :=
  cut r 2 10 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_2_6_8s (r : Model) (b0 : q6908 r) : ¬Clash r.a r.g r.d 0 2 6 8 :=
  cut r 0 2 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_6s (r : Model) (b0 : q6909 r) : ¬Clash r.a r.g r.d 2 0 8 6 :=
  cut r 2 0 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_3_8_9s (r : Model) (b0 : q7491 r) : ¬Clash r.a r.g r.d 2 3 8 9 :=
  cut r 2 3 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_8s (r : Model) (b0 : q7492 r) : ¬Clash r.a r.g r.d 3 2 9 8 :=
  cut r 3 2 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_8_9s (r : Model) (b0 : q7493 r) : ¬Clash r.a r.g r.d 2 4 8 9 :=
  cut r 2 4 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_8s (r : Model) (b0 : q7494 r) : ¬Clash r.a r.g r.d 4 2 9 8 :=
  cut r 4 2 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_8_9s (r : Model) (b0 : q7500 r) : ¬Clash r.a r.g r.d 2 10 8 9 :=
  cut r 2 10 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_7_8_6s (r : Model) (b0 : q7298 r) : ¬Clash r.a r.g r.d 3 7 8 6 :=
  cut r 3 7 8 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_8_6s (r : Model) (b0 : q7300 r) : ¬Clash r.a r.g r.d 3 10 8 6 :=
  cut r 3 10 8 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_4_8_9s (r : Model) (b0 : q7511 r) : ¬Clash r.a r.g r.d 3 4 8 9 :=
  cut r 3 4 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_8s (r : Model) (b0 : q7512 r) : ¬Clash r.a r.g r.d 4 3 9 8 :=
  cut r 4 3 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_8_9s (r : Model) (b0 : q7518 r) : ¬Clash r.a r.g r.d 3 10 8 9 :=
  cut r 3 10 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_4_8_10s (r : Model) (b0 : q7519 r) : ¬Clash r.a r.g r.d 3 4 8 10 :=
  cut r 3 4 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_8s (r : Model) (b0 : q7520 r) : ¬Clash r.a r.g r.d 4 3 10 8 :=
  cut r 4 3 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_8_10s (r : Model) (b0 : q7521 r) : ¬Clash r.a r.g r.d 3 5 8 10 :=
  cut r 3 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_8s (r : Model) (b0 : q7522 r) : ¬Clash r.a r.g r.d 5 3 10 8 :=
  cut r 5 3 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_8_10s (r : Model) (b0 : q7525 r) : ¬Clash r.a r.g r.d 3 7 8 10 :=
  cut r 3 7 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_8_10s (r : Model) (b0 : q7526 r) : ¬Clash r.a r.g r.d 3 9 8 10 :=
  cut r 3 9 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_8_5s (r : Model) (b0 : q7136 r) : ¬Clash r.a r.g r.d 4 2 8 5 :=
  cut r 4 2 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_5_8s (r : Model) (b0 : q7135 r) : ¬Clash r.a r.g r.d 2 4 5 8 :=
  cut r 2 4 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_6s (r : Model) (b0 : q7223 r) : ¬Clash r.a r.g r.d 4 1 8 6 :=
  cut r 4 1 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_6_8s (r : Model) (b0 : q7222 r) : ¬Clash r.a r.g r.d 1 4 6 8 :=
  cut r 1 4 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_6s (r : Model) (b0 : q7295 r) : ¬Clash r.a r.g r.d 4 3 8 6 :=
  cut r 4 3 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_8s (r : Model) (b0 : q7294 r) : ¬Clash r.a r.g r.d 3 4 6 8 :=
  cut r 3 4 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_7s (r : Model) (b0 : q7352 r) : ¬Clash r.a r.g r.d 4 1 8 7 :=
  cut r 4 1 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_8s (r : Model) (b0 : q7351 r) : ¬Clash r.a r.g r.d 1 4 7 8 :=
  cut r 1 4 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_8_7s (r : Model) (b0 : q7386 r) : ¬Clash r.a r.g r.d 4 2 8 7 :=
  cut r 4 2 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_8s (r : Model) (b0 : q7385 r) : ¬Clash r.a r.g r.d 2 4 7 8 :=
  cut r 2 4 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_8_7s (r : Model) (b0 : q7414 r) : ¬Clash r.a r.g r.d 4 3 8 7 :=
  cut r 4 3 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_7_8s (r : Model) (b0 : q7413 r) : ¬Clash r.a r.g r.d 3 4 7 8 :=
  cut r 3 4 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_8_9s (r : Model) (b0 : q7472 r) : ¬Clash r.a r.g r.d 4 1 8 9 :=
  cut r 4 1 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_8s (r : Model) (b0 : q7471 r) : ¬Clash r.a r.g r.d 1 4 9 8 :=
  cut r 1 4 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_8_9s (r : Model) (b0 : q7494 r) : ¬Clash r.a r.g r.d 4 2 8 9 :=
  cut r 4 2 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_9_us (r : Model) (u : Fin 11) (b0 : q6692 r) : ¬Clash r.a r.g r.d 2 8 9 u :=
  cut r 2 8 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_9_8s (r : Model) (b0 : q7493 r) : ¬Clash r.a r.g r.d 2 4 9 8 :=
  cut r 2 4 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_8_9s (r : Model) (b0 : q7527 r) : ¬Clash r.a r.g r.d 4 5 8 9 :=
  cut r 4 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_9_8s (r : Model) (b0 : q7528 r) : ¬Clash r.a r.g r.d 5 4 9 8 :=
  cut r 5 4 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_8_9s (r : Model) (b0 : q7529 r) : ¬Clash r.a r.g r.d 4 6 8 9 :=
  cut r 4 6 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_9_8s (r : Model) (b0 : q7530 r) : ¬Clash r.a r.g r.d 6 4 9 8 :=
  cut r 6 4 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_8_9s (r : Model) (b0 : q7531 r) : ¬Clash r.a r.g r.d 4 7 8 9 :=
  cut r 4 7 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_4_9_8p (r : Model) (b0 : ¬q740 r) : ¬Clash r.a r.g r.d 7 4 9 8 :=
  cut r 7 4 9 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_8_9s (r : Model) (b0 : q7532 r) : ¬Clash r.a r.g r.d 4 10 8 9 :=
  cut r 4 10 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_1_8_10s (r : Model) (b0 : q7484 r) : ¬Clash r.a r.g r.d 4 1 8 10 :=
  cut r 4 1 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_10_us (r : Model) (u : Fin 11) (b0 : q6717 r) : ¬Clash r.a r.g r.d 1 8 10 u :=
  cut r 1 8 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_4_10_8s (r : Model) (b0 : q7483 r) : ¬Clash r.a r.g r.d 1 4 10 8 :=
  cut r 1 4 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_2_8_10s (r : Model) (b0 : q7504 r) : ¬Clash r.a r.g r.d 4 2 8 10 :=
  cut r 4 2 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_10_us (r : Model) (u : Fin 11) (b0 : q6718 r) : ¬Clash r.a r.g r.d 2 8 10 u :=
  cut r 2 8 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_10_8s (r : Model) (b0 : q7503 r) : ¬Clash r.a r.g r.d 2 4 10 8 :=
  cut r 2 4 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_8_10s (r : Model) (b0 : q7535 r) : ¬Clash r.a r.g r.d 4 6 8 10 :=
  cut r 4 6 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_4_10_8s (r : Model) (b0 : q7536 r) : ¬Clash r.a r.g r.d 6 4 10 8 :=
  cut r 6 4 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_8_10s (r : Model) (b0 : q7537 r) : ¬Clash r.a r.g r.d 4 7 8 10 :=
  cut r 4 7 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_9_8_10s (r : Model) (b0 : q7538 r) : ¬Clash r.a r.g r.d 4 9 8 10 :=
  cut r 4 9 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_8_6s (r : Model) (b0 : q7297 r) : ¬Clash r.a r.g r.d 5 3 8 6 :=
  cut r 5 3 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_8s (r : Model) (b0 : q7296 r) : ¬Clash r.a r.g r.d 3 5 6 8 :=
  cut r 3 5 6 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_8_7s (r : Model) (b0 : q7388 r) : ¬Clash r.a r.g r.d 5 2 8 7 :=
  cut r 5 2 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_7_8s (r : Model) (b0 : q7387 r) : ¬Clash r.a r.g r.d 2 5 7 8 :=
  cut r 2 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_7s (r : Model) (b0 : q7416 r) : ¬Clash r.a r.g r.d 5 3 8 7 :=
  cut r 5 3 8 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_8s (r : Model) (b0 : q7415 r) : ¬Clash r.a r.g r.d 3 5 7 8 :=
  cut r 3 5 7 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_8_9s (r : Model) (b0 : q7474 r) : ¬Clash r.a r.g r.d 5 1 8 9 :=
  cut r 5 1 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_9_8s (r : Model) (b0 : q7473 r) : ¬Clash r.a r.g r.d 1 5 9 8 :=
  cut r 1 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_8_9s (r : Model) (b0 : q7496 r) : ¬Clash r.a r.g r.d 5 2 8 9 :=
  cut r 5 2 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_9_8s (r : Model) (b0 : q7495 r) : ¬Clash r.a r.g r.d 2 5 9 8 :=
  cut r 2 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_8_9s (r : Model) (b0 : q7514 r) : ¬Clash r.a r.g r.d 5 3 8 9 :=
  cut r 5 3 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_8s (r : Model) (b0 : q7513 r) : ¬Clash r.a r.g r.d 3 5 9 8 :=
  cut r 3 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_8_9s (r : Model) (b0 : q7528 r) : ¬Clash r.a r.g r.d 5 4 8 9 :=
  cut r 5 4 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_8s (r : Model) (b0 : q7527 r) : ¬Clash r.a r.g r.d 4 5 9 8 :=
  cut r 4 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_8_9s (r : Model) (b0 : q7539 r) : ¬Clash r.a r.g r.d 5 6 8 9 :=
  cut r 5 6 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_9_8s (r : Model) (b0 : q7540 r) : ¬Clash r.a r.g r.d 6 5 9 8 :=
  cut r 6 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_8_9s (r : Model) (b0 : q7541 r) : ¬Clash r.a r.g r.d 5 7 8 9 :=
  cut r 5 7 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_10_8_9s (r : Model) (b0 : q7542 r) : ¬Clash r.a r.g r.d 5 10 8 9 :=
  cut r 5 10 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_6_8_10s (r : Model) (b0 : q7543 r) : ¬Clash r.a r.g r.d 5 6 8 10 :=
  cut r 5 6 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_5_10_8s (r : Model) (b0 : q7544 r) : ¬Clash r.a r.g r.d 6 5 10 8 :=
  cut r 6 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_7_8_10s (r : Model) (b0 : q7545 r) : ¬Clash r.a r.g r.d 5 7 8 10 :=
  cut r 5 7 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_5_10_8p (r : Model) (b0 : ¬q855 r) : ¬Clash r.a r.g r.d 7 5 10 8 :=
  cut r 7 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_8_10s (r : Model) (b0 : q7546 r) : ¬Clash r.a r.g r.d 5 9 8 10 :=
  cut r 5 9 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_6_10_8s (r : Model) (b0 : q7019 r) : ¬Clash r.a r.g r.d 0 6 10 8 :=
  cut r 0 6 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_0_8_10s (r : Model) (b0 : q7020 r) : ¬Clash r.a r.g r.d 6 0 8 10 :=
  cut r 6 0 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_1_8_7s (r : Model) (b0 : q7356 r) : ¬Clash r.a r.g r.d 6 1 8 7 :=
  cut r 6 1 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_7_8s (r : Model) (b0 : q7355 r) : ¬Clash r.a r.g r.d 1 6 7 8 :=
  cut r 1 6 7 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_8_7s (r : Model) (b0 : q7390 r) : ¬Clash r.a r.g r.d 6 2 8 7 :=
  cut r 6 2 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_7_8s (r : Model) (b0 : q7389 r) : ¬Clash r.a r.g r.d 2 6 7 8 :=
  cut r 2 6 7 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_8_7s (r : Model) (b0 : q7418 r) : ¬Clash r.a r.g r.d 6 3 8 7 :=
  cut r 6 3 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_7_8s (r : Model) (b0 : q7417 r) : ¬Clash r.a r.g r.d 3 6 7 8 :=
  cut r 3 6 7 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_8_9s (r : Model) (b0 : q7498 r) : ¬Clash r.a r.g r.d 6 2 8 9 :=
  cut r 6 2 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_9_8s (r : Model) (b0 : q7497 r) : ¬Clash r.a r.g r.d 2 6 9 8 :=
  cut r 2 6 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_8_9s (r : Model) (b0 : q7516 r) : ¬Clash r.a r.g r.d 6 3 8 9 :=
  cut r 6 3 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_9_8s (r : Model) (b0 : q7515 r) : ¬Clash r.a r.g r.d 3 6 9 8 :=
  cut r 3 6 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_8_9s (r : Model) (b0 : q7530 r) : ¬Clash r.a r.g r.d 6 4 8 9 :=
  cut r 6 4 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_9_8s (r : Model) (b0 : q7529 r) : ¬Clash r.a r.g r.d 4 6 9 8 :=
  cut r 4 6 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_8_9s (r : Model) (b0 : q7540 r) : ¬Clash r.a r.g r.d 6 5 8 9 :=
  cut r 6 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_9_8s (r : Model) (b0 : q7539 r) : ¬Clash r.a r.g r.d 5 6 9 8 :=
  cut r 5 6 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_4_8_10s (r : Model) (b0 : q7536 r) : ¬Clash r.a r.g r.d 6 4 8 10 :=
  cut r 6 4 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_6_10_8s (r : Model) (b0 : q7535 r) : ¬Clash r.a r.g r.d 4 6 10 8 :=
  cut r 4 6 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_6_7s (r : Model) (b0 : q7047 r) : ¬Clash r.a r.g r.d 0 1 6 7 :=
  cut r 0 1 6 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_7_6s (r : Model) (b0 : q7048 r) : ¬Clash r.a r.g r.d 1 0 7 6 :=
  cut r 1 0 7 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_5_8s (r : Model) (b0 : q7094 r) : ¬Clash r.a r.g r.d 1 7 5 8 :=
  cut r 1 7 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_2_8_9p (r : Model) (b0 : ¬q479 r) : ¬Clash r.a r.g r.d 7 2 8 9 :=
  cut r 7 2 8 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_9_8s (r : Model) (b0 : q7499 r) : ¬Clash r.a r.g r.d 2 7 9 8 :=
  cut r 2 7 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_9_8s (r : Model) (b0 : q7517 r) : ¬Clash r.a r.g r.d 3 7 9 8 :=
  cut r 3 7 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_9_8s (r : Model) (b0 : q7531 r) : ¬Clash r.a r.g r.d 4 7 9 8 :=
  cut r 4 7 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_7_9_8s (r : Model) (b0 : q7541 r) : ¬Clash r.a r.g r.d 5 7 9 8 :=
  cut r 5 7 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_6_8_9p (r : Model) (b0 : ¬q961 r) : ¬Clash r.a r.g r.d 7 6 8 9 :=
  cut r 7 6 8 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_7_9_8p (r : Model) (b0 : ¬q1055 r) : ¬Clash r.a r.g r.d 6 7 9 8 :=
  cut r 6 7 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_10_8s (r : Model) (b0 : q7509 r) : ¬Clash r.a r.g r.d 2 7 10 8 :=
  cut r 2 7 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_10_8s (r : Model) (b0 : q7537 r) : ¬Clash r.a r.g r.d 4 7 10 8 :=
  cut r 4 7 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_9_10_8s (r : Model) (b0 : q7538 r) : ¬Clash r.a r.g r.d 4 9 10 8 :=
  cut r 4 9 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_7_10s (r : Model) (b0 : q6969 r) : ¬Clash r.a r.g r.d 0 2 7 10 :=
  cut r 0 2 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_0_10_7s (r : Model) (b0 : q6970 r) : ¬Clash r.a r.g r.d 2 0 10 7 :=
  cut r 2 0 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_4_6_10s (r : Model) (b0 : q6928 r) : ¬Clash r.a r.g r.d 0 4 6 10 :=
  cut r 0 4 6 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_0_10_6s (r : Model) (b0 : q6929 r) : ¬Clash r.a r.g r.d 4 0 10 6 :=
  cut r 4 0 10 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_10_5_8s (r : Model) (b0 : q7140 r) : ¬Clash r.a r.g r.d 2 10 5 8 :=
  cut r 2 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_10_9_8s (r : Model) (b0 : q7478 r) : ¬Clash r.a r.g r.d 1 10 9 8 :=
  cut r 1 10 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_9_8s (r : Model) (b0 : q7500 r) : ¬Clash r.a r.g r.d 2 10 9 8 :=
  cut r 2 10 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_10_9_8s (r : Model) (b0 : q7518 r) : ¬Clash r.a r.g r.d 3 10 9 8 :=
  cut r 3 10 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut4_10_9_8s (r : Model) (b0 : q7532 r) : ¬Clash r.a r.g r.d 4 10 9 8 :=
  cut r 4 10 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_10_9_8s (r : Model) (b0 : q7542 r) : ¬Clash r.a r.g r.d 5 10 9 8 :=
  cut r 5 10 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_9_6_10s (r : Model) (b0 : q6956 r) : ¬Clash r.a r.g r.d 0 9 6 10 :=
  cut r 0 9 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut0_1_10_9s (r : Model) (b0 : q7065 r) : ¬Clash r.a r.g r.d 0 1 10 9 :=
  cut r 0 1 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_9_10s (r : Model) (b0 : q7066 r) : ¬Clash r.a r.g r.d 1 0 9 10 :=
  cut r 1 0 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_10_9_7s (r : Model) (b0 : q7370 r) : ¬Clash r.a r.g r.d 1 10 9 7 :=
  cut r 1 10 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_7_9_10s (r : Model) (b0 : q7557 r) : ¬Clash r.a r.g r.d 1 7 9 10 :=
  cut r 1 7 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut0_1_8_9s (r : Model) (b0 : q7061 r) : ¬Clash r.a r.g r.d 0 1 8 9 :=
  cut r 0 1 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_8s (r : Model) (b0 : q7062 r) : ¬Clash r.a r.g r.d 1 0 9 8 :=
  cut r 1 0 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_9_10s (r : Model) (b0 : q7558 r) : ¬Clash r.a r.g r.d 1 8 9 10 :=
  cut r 1 8 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut0_2_7_9s (r : Model) (b0 : q6967 r) : ¬Clash r.a r.g r.d 0 2 7 9 :=
  cut r 0 2 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_7s (r : Model) (b0 : q6968 r) : ¬Clash r.a r.g r.d 2 0 9 7 :=
  cut r 2 0 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_10_9_7s (r : Model) (b0 : q7402 r) : ¬Clash r.a r.g r.d 2 10 9 7 :=
  cut r 2 10 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_6_9_10s (r : Model) (b0 : q7565 r) : ¬Clash r.a r.g r.d 2 6 9 10 :=
  cut r 2 6 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_2_10_9s (r : Model) (b0 : q7566 r) : ¬Clash r.a r.g r.d 6 2 10 9 :=
  cut r 6 2 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_8_9s (r : Model) (b0 : q7001 r) : ¬Clash r.a r.g r.d 0 2 8 9 :=
  cut r 0 2 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_9_8s (r : Model) (b0 : q7002 r) : ¬Clash r.a r.g r.d 2 0 9 8 :=
  cut r 2 0 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut2_8_9_10s (r : Model) (b0 : q7568 r) : ¬Clash r.a r.g r.d 2 8 9 10 :=
  cut r 2 8 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_9_5s (r : Model) (b0 : q7100 r) : ¬Clash r.a r.g r.d 3 1 9 5 :=
  cut r 3 1 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_5_9s (r : Model) (b0 : q7099 r) : ¬Clash r.a r.g r.d 1 3 5 9 :=
  cut r 1 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_5s (r : Model) (b0 : q7142 r) : ¬Clash r.a r.g r.d 3 2 9 5 :=
  cut r 3 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_5_9s (r : Model) (b0 : q7141 r) : ¬Clash r.a r.g r.d 2 3 5 9 :=
  cut r 2 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_6s (r : Model) (b0 : q7270 r) : ¬Clash r.a r.g r.d 3 2 9 6 :=
  cut r 3 2 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_6_9s (r : Model) (b0 : q7269 r) : ¬Clash r.a r.g r.d 2 3 6 9 :=
  cut r 2 3 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_6s (r : Model) (b0 : q7301 r) : ¬Clash r.a r.g r.d 3 4 9 6 :=
  cut r 3 4 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_9s (r : Model) (b0 : q7302 r) : ¬Clash r.a r.g r.d 4 3 6 9 :=
  cut r 4 3 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_7s (r : Model) (b0 : q7421 r) : ¬Clash r.a r.g r.d 3 4 9 7 :=
  cut r 3 4 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_7_9s (r : Model) (b0 : q7422 r) : ¬Clash r.a r.g r.d 4 3 7 9 :=
  cut r 4 3 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_5_9s (r : Model) (b0 : q6845 r) : ¬Clash r.a r.g r.d 0 3 5 9 :=
  cut r 0 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_5s (r : Model) (b0 : q6846 r) : ¬Clash r.a r.g r.d 3 0 9 5 :=
  cut r 3 0 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_5_9_10s (r : Model) (b0 : q7571 r) : ¬Clash r.a r.g r.d 3 5 9 10 :=
  cut r 3 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_9s (r : Model) (b0 : q7572 r) : ¬Clash r.a r.g r.d 5 3 10 9 :=
  cut r 5 3 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_2_9_5s (r : Model) (b0 : q7144 r) : ¬Clash r.a r.g r.d 4 2 9 5 :=
  cut r 4 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_5_9s (r : Model) (b0 : q7143 r) : ¬Clash r.a r.g r.d 2 4 5 9 :=
  cut r 2 4 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_7s (r : Model) (b0 : q7364 r) : ¬Clash r.a r.g r.d 4 1 9 7 :=
  cut r 4 1 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_9s (r : Model) (b0 : q7363 r) : ¬Clash r.a r.g r.d 1 4 7 9 :=
  cut r 1 4 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_7s (r : Model) (b0 : q7396 r) : ¬Clash r.a r.g r.d 4 2 9 7 :=
  cut r 4 2 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_9s (r : Model) (b0 : q7395 r) : ¬Clash r.a r.g r.d 2 4 7 9 :=
  cut r 2 4 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_8s (r : Model) (b0 : q7472 r) : ¬Clash r.a r.g r.d 4 1 9 8 :=
  cut r 4 1 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_8_9s (r : Model) (b0 : q7471 r) : ¬Clash r.a r.g r.d 1 4 8 9 :=
  cut r 1 4 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_9_10s (r : Model) (b0 : q7552 r) : ¬Clash r.a r.g r.d 4 1 9 10 :=
  cut r 4 1 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut1_4_10_9s (r : Model) (b0 : q7551 r) : ¬Clash r.a r.g r.d 1 4 10 9 :=
  cut r 1 4 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_2_9_10s (r : Model) (b0 : q7562 r) : ¬Clash r.a r.g r.d 4 2 9 10 :=
  cut r 4 2 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_4_10_9s (r : Model) (b0 : q7561 r) : ¬Clash r.a r.g r.d 2 4 10 9 :=
  cut r 2 4 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_3_9_10s (r : Model) (b0 : q7570 r) : ¬Clash r.a r.g r.d 4 3 9 10 :=
  cut r 4 3 9 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_4_10_9s (r : Model) (b0 : q7569 r) : ¬Clash r.a r.g r.d 3 4 10 9 :=
  cut r 3 4 10 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_9_10s (r : Model) (b0 : q7577 r) : ¬Clash r.a r.g r.d 4 5 9 10 :=
  cut r 4 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_4_10_9s (r : Model) (b0 : q7578 r) : ¬Clash r.a r.g r.d 5 4 10 9 :=
  cut r 5 4 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_6_9_10s (r : Model) (b0 : q7579 r) : ¬Clash r.a r.g r.d 4 6 9 10 :=
  cut r 4 6 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_4_10_9s (r : Model) (b0 : q7580 r) : ¬Clash r.a r.g r.d 6 4 10 9 :=
  cut r 6 4 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_9_10s (r : Model) (b0 : q7581 r) : ¬Clash r.a r.g r.d 4 7 9 10 :=
  cut r 4 7 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut4_8_9_10s (r : Model) (b0 : q7582 r) : ¬Clash r.a r.g r.d 4 8 9 10 :=
  cut r 4 8 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_9_6s (r : Model) (b0 : q7274 r) : ¬Clash r.a r.g r.d 5 2 9 6 :=
  cut r 5 2 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_6_9s (r : Model) (b0 : q7273 r) : ¬Clash r.a r.g r.d 2 5 6 9 :=
  cut r 2 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_9_7s (r : Model) (b0 : q7398 r) : ¬Clash r.a r.g r.d 5 2 9 7 :=
  cut r 5 2 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_7_9s (r : Model) (b0 : q7397 r) : ¬Clash r.a r.g r.d 2 5 7 9 :=
  cut r 2 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_7s (r : Model) (b0 : q7424 r) : ¬Clash r.a r.g r.d 5 3 9 7 :=
  cut r 5 3 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_7_9s (r : Model) (b0 : q7423 r) : ¬Clash r.a r.g r.d 3 5 7 9 :=
  cut r 3 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
