import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut2_7_6_9s (r : Model) (b0 : q7275 r) : ¬Clash r.a r.g r.d 2 7 6 9 :=
  cut r 2 7 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_10_9s (r : Model) (b0 : q7575 r) : ¬Clash r.a r.g r.d 3 7 10 9 :=
  cut r 3 7 10 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_7_10_9s (r : Model) (b0 : q7585 r) : ¬Clash r.a r.g r.d 5 7 10 9 :=
  cut r 5 7 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut1_0_10_8s (r : Model) (b0 : q7064 r) : ¬Clash r.a r.g r.d 1 0 10 8 :=
  cut r 1 0 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_8_10s (r : Model) (b0 : q7063 r) : ¬Clash r.a r.g r.d 0 1 8 10 :=
  cut r 0 1 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_8_6_9s (r : Model) (b0 : q7238 r) : ¬Clash r.a r.g r.d 1 8 6 9 :=
  cut r 1 8 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_5_9s (r : Model) (b0 : q7147 r) : ¬Clash r.a r.g r.d 2 8 5 9 :=
  cut r 2 8 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_6_9s (r : Model) (b0 : q7328 r) : ¬Clash r.a r.g r.d 4 8 6 9 :=
  cut r 4 8 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_10_7_9s (r : Model) (b0 : q7370 r) : ¬Clash r.a r.g r.d 1 10 7 9 :=
  cut r 1 10 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_2_5_10s (r : Model) (b0 : q7107 r) : ¬Clash r.a r.g r.d 1 2 5 10 :=
  cut r 1 2 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_10_5s (r : Model) (b0 : q7108 r) : ¬Clash r.a r.g r.d 2 1 10 5 :=
  cut r 2 1 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_10_7s (r : Model) (b0 : q7407 r) : ¬Clash r.a r.g r.d 2 5 10 7 :=
  cut r 2 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_2_7_10s (r : Model) (b0 : q7408 r) : ¬Clash r.a r.g r.d 5 2 7 10 :=
  cut r 5 2 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_6_10s (r : Model) (b0 : q7242 r) : ¬Clash r.a r.g r.d 1 3 6 10 :=
  cut r 1 3 6 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_10_6s (r : Model) (b0 : q7243 r) : ¬Clash r.a r.g r.d 3 1 10 6 :=
  cut r 3 1 10 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_10_8s (r : Model) (b0 : q7525 r) : ¬Clash r.a r.g r.d 3 7 10 8 :=
  cut r 3 7 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_9_10_5s (r : Model) (b0 : q7206 r) : ¬Clash r.a r.g r.d 4 9 10 5 :=
  cut r 4 9 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_10_8s (r : Model) (b0 : q7533 r) : ¬Clash r.a r.g r.d 4 5 10 8 :=
  cut r 4 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_8_10s (r : Model) (b0 : q7534 r) : ¬Clash r.a r.g r.d 5 4 8 10 :=
  cut r 5 4 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_4_10_8s (r : Model) (b0 : q7534 r) : ¬Clash r.a r.g r.d 5 4 10 8 :=
  cut r 5 4 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_8_10s (r : Model) (b0 : q7533 r) : ¬Clash r.a r.g r.d 4 5 8 10 :=
  cut r 4 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_7_10_8s (r : Model) (b0 : q7545 r) : ¬Clash r.a r.g r.d 5 7 10 8 :=
  cut r 5 7 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_5_8_10p (r : Model) (b0 : ¬q855 r) : ¬Clash r.a r.g r.d 7 5 8 10 :=
  cut r 7 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_8_10_9s (r : Model) (b0 : q7586 r) : ¬Clash r.a r.g r.d 5 8 10 9 :=
  cut r 5 8 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_5_10s (r : Model) (b0 : q7153 r) : ¬Clash r.a r.g r.d 2 6 5 10 :=
  cut r 2 6 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_3_10_8s (r : Model) (b0 : q7524 r) : ¬Clash r.a r.g r.d 6 3 10 8 :=
  cut r 6 3 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_6_8_10s (r : Model) (b0 : q7523 r) : ¬Clash r.a r.g r.d 3 6 8 10 :=
  cut r 3 6 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_6_10s (r : Model) (b0 : q7285 r) : ¬Clash r.a r.g r.d 2 8 6 10 :=
  cut r 2 8 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_8_6_10s (r : Model) (b0 : q7333 r) : ¬Clash r.a r.g r.d 4 8 6 10 :=
  cut r 4 8 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_9_6_8s (r : Model) (b0 : q7227 r) : ¬Clash r.a r.g r.d 1 9 6 8 :=
  cut r 1 9 6 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_9_8_10s (r : Model) (b0 : q7490 r) : ¬Clash r.a r.g r.d 1 9 8 10 :=
  cut r 1 9 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut1_9_5_10s (r : Model) (b0 : q7116 r) : ¬Clash r.a r.g r.d 1 9 5 10 :=
  cut r 1 9 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_5_10s (r : Model) (b0 : q7156 r) : ¬Clash r.a r.g r.d 2 9 5 10 :=
  cut r 2 9 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_6_10s (r : Model) (b0 : q7286 r) : ¬Clash r.a r.g r.d 2 9 6 10 :=
  cut r 2 9 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_4_6_8s (r : Model) (b0 : q7262 r) : ¬Clash r.a r.g r.d 2 4 6 8 :=
  cut r 2 4 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_8_6s (r : Model) (b0 : q7263 r) : ¬Clash r.a r.g r.d 4 2 8 6 :=
  cut r 4 2 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_10_8s (r : Model) (b0 : q7507 r) : ¬Clash r.a r.g r.d 2 6 10 8 :=
  cut r 2 6 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_8_10s (r : Model) (b0 : q7508 r) : ¬Clash r.a r.g r.d 6 2 8 10 :=
  cut r 6 2 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_5_8s (r : Model) (b0 : q7139 r) : ¬Clash r.a r.g r.d 2 9 5 8 :=
  cut r 2 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_8_9s (r : Model) (b0 : q7497 r) : ¬Clash r.a r.g r.d 2 6 8 9 :=
  cut r 2 6 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_9_8s (r : Model) (b0 : q7498 r) : ¬Clash r.a r.g r.d 6 2 9 8 :=
  cut r 6 2 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_8_10s (r : Model) (b0 : q7507 r) : ¬Clash r.a r.g r.d 2 6 8 10 :=
  cut r 2 6 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_2_10_8s (r : Model) (b0 : q7508 r) : ¬Clash r.a r.g r.d 6 2 10 8 :=
  cut r 6 2 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_8_9_6s (r : Model) (b0 : q7276 r) : ¬Clash r.a r.g r.d 2 8 9 6 :=
  cut r 2 8 9 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_9_7s (r : Model) (b0 : q7397 r) : ¬Clash r.a r.g r.d 2 5 9 7 :=
  cut r 2 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_7_9s (r : Model) (b0 : q7398 r) : ¬Clash r.a r.g r.d 5 2 7 9 :=
  cut r 5 2 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_6_8s (r : Model) (b0 : q7260 r) : ¬Clash r.a r.g r.d 2 3 6 8 :=
  cut r 2 3 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_8_6s (r : Model) (b0 : q7261 r) : ¬Clash r.a r.g r.d 3 2 8 6 :=
  cut r 3 2 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_9_8s (r : Model) (b0 : q7491 r) : ¬Clash r.a r.g r.d 2 3 9 8 :=
  cut r 2 3 9 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_8_9s (r : Model) (b0 : q7492 r) : ¬Clash r.a r.g r.d 3 2 8 9 :=
  cut r 3 2 8 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_10_8s (r : Model) (b0 : q7501 r) : ¬Clash r.a r.g r.d 2 3 10 8 :=
  cut r 2 3 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_2_8_10s (r : Model) (b0 : q7502 r) : ¬Clash r.a r.g r.d 3 2 8 10 :=
  cut r 3 2 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_10_8s (r : Model) (b0 : q7510 r) : ¬Clash r.a r.g r.d 2 9 10 8 :=
  cut r 2 9 10 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_7_9s (r : Model) (b0 : q7393 r) : ¬Clash r.a r.g r.d 2 3 7 9 :=
  cut r 2 3 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_7s (r : Model) (b0 : q7394 r) : ¬Clash r.a r.g r.d 3 2 9 7 :=
  cut r 3 2 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_7_10s (r : Model) (b0 : q7403 r) : ¬Clash r.a r.g r.d 2 3 7 10 :=
  cut r 2 3 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_7s (r : Model) (b0 : q7404 r) : ¬Clash r.a r.g r.d 3 2 10 7 :=
  cut r 3 2 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_8_10s (r : Model) (b0 : q7501 r) : ¬Clash r.a r.g r.d 2 3 8 10 :=
  cut r 2 3 8 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_8s (r : Model) (b0 : q7502 r) : ¬Clash r.a r.g r.d 3 2 10 8 :=
  cut r 3 2 10 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_7_10s (r : Model) (b0 : q7407 r) : ¬Clash r.a r.g r.d 2 5 7 10 :=
  cut r 2 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_7s (r : Model) (b0 : q7408 r) : ¬Clash r.a r.g r.d 5 2 10 7 :=
  cut r 5 2 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_6_5s (r : Model) (b0 : q7117 r) : ¬Clash r.a r.g r.d 2 3 6 5 :=
  cut r 2 3 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_5_6s (r : Model) (b0 : q7118 r) : ¬Clash r.a r.g r.d 3 2 5 6 :=
  cut r 3 2 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_7_5s (r : Model) (b0 : q7125 r) : ¬Clash r.a r.g r.d 2 3 7 5 :=
  cut r 2 3 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_5_7s (r : Model) (b0 : q7126 r) : ¬Clash r.a r.g r.d 3 2 5 7 :=
  cut r 3 2 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_5_8s (r : Model) (b0 : q7171 r) : ¬Clash r.a r.g r.d 3 6 5 8 :=
  cut r 3 6 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_5_8s (r : Model) (b0 : q7172 r) : ¬Clash r.a r.g r.d 3 7 5 8 :=
  cut r 3 7 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_5_9s (r : Model) (b0 : q7200 r) : ¬Clash r.a r.g r.d 4 7 5 9 :=
  cut r 4 7 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_5_10s (r : Model) (b0 : q7204 r) : ¬Clash r.a r.g r.d 4 7 5 10 :=
  cut r 4 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_9_5s (r : Model) (b0 : q7177 r) : ¬Clash r.a r.g r.d 3 6 9 5 :=
  cut r 3 6 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_7_5s (r : Model) (b0 : q7129 r) : ¬Clash r.a r.g r.d 2 6 7 5 :=
  cut r 2 6 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_10_7s (r : Model) (b0 : q7403 r) : ¬Clash r.a r.g r.d 2 3 10 7 :=
  cut r 2 3 10 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_2_7_10s (r : Model) (b0 : q7404 r) : ¬Clash r.a r.g r.d 3 2 7 10 :=
  cut r 3 2 7 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_6_9_7s (r : Model) (b0 : q7399 r) : ¬Clash r.a r.g r.d 2 6 9 7 :=
  cut r 2 6 9 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_7_9s (r : Model) (b0 : q7400 r) : ¬Clash r.a r.g r.d 6 2 7 9 :=
  cut r 6 2 7 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_9_5s (r : Model) (b0 : q7178 r) : ¬Clash r.a r.g r.d 3 7 9 5 :=
  cut r 3 7 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_7_9s (r : Model) (b0 : q7399 r) : ¬Clash r.a r.g r.d 2 6 7 9 :=
  cut r 2 6 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_9_7s (r : Model) (b0 : q7400 r) : ¬Clash r.a r.g r.d 6 2 9 7 :=
  cut r 6 2 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_5_6s (r : Model) (b0 : q7117 r) : ¬Clash r.a r.g r.d 2 3 5 6 :=
  cut r 2 3 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_5s (r : Model) (b0 : q7118 r) : ¬Clash r.a r.g r.d 3 2 6 5 :=
  cut r 3 2 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_7_6s (r : Model) (b0 : q7251 r) : ¬Clash r.a r.g r.d 2 3 7 6 :=
  cut r 2 3 7 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_7s (r : Model) (b0 : q7252 r) : ¬Clash r.a r.g r.d 3 2 6 7 :=
  cut r 3 2 6 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_8_6s (r : Model) (b0 : q7260 r) : ¬Clash r.a r.g r.d 2 3 8 6 :=
  cut r 2 3 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_8s (r : Model) (b0 : q7261 r) : ¬Clash r.a r.g r.d 3 2 6 8 :=
  cut r 3 2 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_10s (r : Model) (b0 : q7310 r) : ¬Clash r.a r.g r.d 3 5 6 10 :=
  cut r 3 5 6 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_10_6s (r : Model) (b0 : q7311 r) : ¬Clash r.a r.g r.d 5 3 10 6 :=
  cut r 5 3 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_7_6_10s (r : Model) (b0 : q7312 r) : ¬Clash r.a r.g r.d 3 7 6 10 :=
  cut r 3 7 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_9_6_10s (r : Model) (b0 : q7334 r) : ¬Clash r.a r.g r.d 4 9 6 10 :=
  cut r 4 9 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_7_8_5s (r : Model) (b0 : q7138 r) : ¬Clash r.a r.g r.d 2 7 8 5 :=
  cut r 2 7 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_8_9_6s (r : Model) (b0 : q7328 r) : ¬Clash r.a r.g r.d 4 8 9 6 :=
  cut r 4 8 9 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_10_6s (r : Model) (b0 : q7313 r) : ¬Clash r.a r.g r.d 3 8 10 6 :=
  cut r 3 8 10 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_9_8_6s (r : Model) (b0 : q7339 r) : ¬Clash r.a r.g r.d 5 9 8 6 :=
  cut r 5 9 8 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_8_7s (r : Model) (b0 : q7383 r) : ¬Clash r.a r.g r.d 2 3 8 7 :=
  cut r 2 3 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_7_8s (r : Model) (b0 : q7384 r) : ¬Clash r.a r.g r.d 3 2 7 8 :=
  cut r 3 2 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_9_7s (r : Model) (b0 : q7393 r) : ¬Clash r.a r.g r.d 2 3 9 7 :=
  cut r 2 3 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_7_9s (r : Model) (b0 : q7394 r) : ¬Clash r.a r.g r.d 3 2 7 9 :=
  cut r 3 2 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_7_9s (r : Model) (b0 : q7424 r) : ¬Clash r.a r.g r.d 5 3 7 9 :=
  cut r 5 3 7 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_7s (r : Model) (b0 : q7423 r) : ¬Clash r.a r.g r.d 3 5 9 7 :=
  cut r 3 5 9 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_7_10s (r : Model) (b0 : q7450 r) : ¬Clash r.a r.g r.d 5 4 7 10 :=
  cut r 5 4 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_7s (r : Model) (b0 : q7449 r) : ¬Clash r.a r.g r.d 4 5 10 7 :=
  cut r 4 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_1_8_6s (r : Model) (b0 : q7219 r) : ¬Clash r.a r.g r.d 2 1 8 6 :=
  cut r 2 1 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_6_8s (r : Model) (b0 : q7218 r) : ¬Clash r.a r.g r.d 1 2 6 8 :=
  cut r 1 2 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_5_8s (r : Model) (b0 : q7133 r) : ¬Clash r.a r.g r.d 2 3 5 8 :=
  cut r 2 3 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_8_5s (r : Model) (b0 : q7134 r) : ¬Clash r.a r.g r.d 3 2 8 5 :=
  cut r 3 2 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_8_5s (r : Model) (b0 : q7195 r) : ¬Clash r.a r.g r.d 4 6 8 5 :=
  cut r 4 6 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_8_5s (r : Model) (b0 : q7197 r) : ¬Clash r.a r.g r.d 4 9 8 5 :=
  cut r 4 9 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_5_7s (r : Model) (b0 : q6832 r) : ¬Clash r.a r.g r.d 2 0 5 7 :=
  cut r 2 0 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_7_5s (r : Model) (b0 : q6831 r) : ¬Clash r.a r.g r.d 0 2 7 5 :=
  cut r 0 2 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_6_8s (r : Model) (b0 : q7266 r) : ¬Clash r.a r.g r.d 2 7 6 8 :=
  cut r 2 7 6 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_6_8s (r : Model) (b0 : q7267 r) : ¬Clash r.a r.g r.d 2 9 6 8 :=
  cut r 2 9 6 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_9_6s (r : Model) (b0 : q7303 r) : ¬Clash r.a r.g r.d 3 5 9 6 :=
  cut r 3 5 9 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_6_9s (r : Model) (b0 : q7304 r) : ¬Clash r.a r.g r.d 5 3 6 9 :=
  cut r 5 3 6 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_9_6s (r : Model) (b0 : q7305 r) : ¬Clash r.a r.g r.d 3 7 9 6 :=
  cut r 3 7 9 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_9_7s (r : Model) (b0 : q7459 r) : ¬Clash r.a r.g r.d 5 6 9 7 :=
  cut r 5 6 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_7_9s (r : Model) (b0 : q7460 r) : ¬Clash r.a r.g r.d 6 5 7 9 :=
  cut r 6 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_8_9s (r : Model) (b0 : q7499 r) : ¬Clash r.a r.g r.d 2 7 8 9 :=
  cut r 2 7 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_0_8_7s (r : Model) (b0 : q6966 r) : ¬Clash r.a r.g r.d 2 0 8 7 :=
  cut r 2 0 8 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_2_7_8s (r : Model) (b0 : q6965 r) : ¬Clash r.a r.g r.d 0 2 7 8 :=
  cut r 0 2 7 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_10_7s (r : Model) (b0 : q7435 r) : ¬Clash r.a r.g r.d 3 8 10 7 :=
  cut r 3 8 10 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_7_8_10s (r : Model) (b0 : q7509 r) : ¬Clash r.a r.g r.d 2 7 8 10 :=
  cut r 2 7 8 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_4_8_5s (r : Model) (b0 : q7169 r) : ¬Clash r.a r.g r.d 3 4 8 5 :=
  cut r 3 4 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_5_8s (r : Model) (b0 : q7170 r) : ¬Clash r.a r.g r.d 4 3 5 8 :=
  cut r 4 3 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_5_7s (r : Model) (b0 : q7165 r) : ¬Clash r.a r.g r.d 3 6 5 7 :=
  cut r 3 6 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_8_5s (r : Model) (b0 : q7198 r) : ¬Clash r.a r.g r.d 4 10 8 5 :=
  cut r 4 10 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_4_5_9s (r : Model) (b0 : q7175 r) : ¬Clash r.a r.g r.d 3 4 5 9 :=
  cut r 3 4 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_9_5s (r : Model) (b0 : q7176 r) : ¬Clash r.a r.g r.d 4 3 9 5 :=
  cut r 4 3 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_10_8s (r : Model) (b0 : q7546 r) : ¬Clash r.a r.g r.d 5 9 10 8 :=
  cut r 5 9 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut4_7_9_5s (r : Model) (b0 : q7200 r) : ¬Clash r.a r.g r.d 4 7 9 5 :=
  cut r 4 7 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_5_6_9s (r : Model) (b0 : q7303 r) : ¬Clash r.a r.g r.d 3 5 6 9 :=
  cut r 3 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_9_6s (r : Model) (b0 : q7304 r) : ¬Clash r.a r.g r.d 5 3 9 6 :=
  cut r 5 3 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_7_9s (r : Model) (b0 : q7425 r) : ¬Clash r.a r.g r.d 3 6 7 9 :=
  cut r 3 6 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_9_7s (r : Model) (b0 : q7426 r) : ¬Clash r.a r.g r.d 6 3 9 7 :=
  cut r 6 3 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_7_10_5s (r : Model) (b0 : q7204 r) : ¬Clash r.a r.g r.d 4 7 10 5 :=
  cut r 4 7 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_8_10_5s (r : Model) (b0 : q7205 r) : ¬Clash r.a r.g r.d 4 8 10 5 :=
  cut r 4 8 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_8_9_5s (r : Model) (b0 : q7201 r) : ¬Clash r.a r.g r.d 4 8 9 5 :=
  cut r 4 8 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_9_5s (r : Model) (b0 : q7199 r) : ¬Clash r.a r.g r.d 4 6 9 5 :=
  cut r 4 6 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_6s (r : Model) (b0 : q7052 r) : ¬Clash r.a r.g r.d 1 0 9 6 :=
  cut r 1 0 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_6_9s (r : Model) (b0 : q7051 r) : ¬Clash r.a r.g r.d 0 1 6 9 :=
  cut r 0 1 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
