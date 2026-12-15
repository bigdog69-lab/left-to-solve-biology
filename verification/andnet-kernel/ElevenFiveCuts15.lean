import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut2_10_z_8s (r : Model) (z : Fin 11) (b0 : q6670 r) : ¬Clash r.a r.g r.d 2 10 z 8 :=
  cut r 2 10 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_6_z_9s (r : Model) (z : Fin 11) (b0 : q6684 r) : ¬Clash r.a r.g r.d 2 6 z 9 :=
  cut r 2 6 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_9_us (r : Model) (u : Fin 11) (b0 : q6686 r) : ¬Clash r.a r.g r.d 6 2 9 u :=
  cut r 6 2 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_z_6s (r : Model) (z : Fin 11) (b0 : q6732 r) : ¬Clash r.a r.g r.d 3 4 z 6 :=
  cut r 3 4 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_6_us (r : Model) (u : Fin 11) (b0 : q6733 r) : ¬Clash r.a r.g r.d 4 3 6 u :=
  cut r 4 3 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_8s (r : Model) (z : Fin 11) (b0 : q6762 r) : ¬Clash r.a r.g r.d 3 10 z 8 :=
  cut r 3 10 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_6_z_9s (r : Model) (z : Fin 11) (b0 : q6769 r) : ¬Clash r.a r.g r.d 3 6 z 9 :=
  cut r 3 6 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_9_us (r : Model) (u : Fin 11) (b0 : q6770 r) : ¬Clash r.a r.g r.d 6 3 9 u :=
  cut r 6 3 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_z_9s (r : Model) (z : Fin 11) (b0 : q6771 r) : ¬Clash r.a r.g r.d 3 7 z 9 :=
  cut r 3 7 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_3_9_us (r : Model) (u : Fin 11) (b0 : q6772 r) : ¬Clash r.a r.g r.d 7 3 9 u :=
  cut r 7 3 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_z_10s (r : Model) (z : Fin 11) (b0 : q6777 r) : ¬Clash r.a r.g r.d 3 4 z 10 :=
  cut r 3 4 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_3_10_us (r : Model) (u : Fin 11) (b0 : q6778 r) : ¬Clash r.a r.g r.d 4 3 10 u :=
  cut r 4 3 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_1_z_5s (r : Model) (z : Fin 11) (b0 : q6499 r) : ¬Clash r.a r.g r.d 0 1 z 5 :=
  cut r 0 1 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_z_5s (r : Model) (z : Fin 11) (b0 : q6722 r) : ¬Clash r.a r.g r.d 2 1 z 5 :=
  cut r 2 1 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_z_5s (r : Model) (z : Fin 11) (b0 : q6553 r) : ¬Clash r.a r.g r.d 4 1 z 5 :=
  cut r 4 1 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_5_us (r : Model) (u : Fin 11) (b0 : q6502 r) : ¬Clash r.a r.g r.d 1 0 5 u :=
  cut r 1 0 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_5_us (r : Model) (u : Fin 11) (b0 : q6721 r) : ¬Clash r.a r.g r.d 1 2 5 u :=
  cut r 1 2 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_5_us (r : Model) (u : Fin 11) (b0 : q6551 r) : ¬Clash r.a r.g r.d 1 4 5 u :=
  cut r 1 4 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_5s (r : Model) (z : Fin 11) (b0 : q6548 r) : ¬Clash r.a r.g r.d 2 3 z 5 :=
  cut r 2 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_5s (r : Model) (z : Fin 11) (b0 : q6724 r) : ¬Clash r.a r.g r.d 4 3 z 5 :=
  cut r 4 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_5_us (r : Model) (u : Fin 11) (b0 : q6550 r) : ¬Clash r.a r.g r.d 3 2 5 u :=
  cut r 3 2 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_5_us (r : Model) (u : Fin 11) (b0 : q6723 r) : ¬Clash r.a r.g r.d 3 4 5 u :=
  cut r 3 4 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_z_6s (r : Model) (z : Fin 11) (b0 : q6505 r) : ¬Clash r.a r.g r.d 0 1 z 6 :=
  cut r 0 1 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_z_6s (r : Model) (z : Fin 11) (b0 : q6731 r) : ¬Clash r.a r.g r.d 2 1 z 6 :=
  cut r 2 1 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_z_6s (r : Model) (z : Fin 11) (b0 : q6586 r) : ¬Clash r.a r.g r.d 4 1 z 6 :=
  cut r 4 1 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_6_us (r : Model) (u : Fin 11) (b0 : q6508 r) : ¬Clash r.a r.g r.d 1 0 6 u :=
  cut r 1 0 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_6_us (r : Model) (u : Fin 11) (b0 : q6730 r) : ¬Clash r.a r.g r.d 1 2 6 u :=
  cut r 1 2 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_6_us (r : Model) (u : Fin 11) (b0 : q6584 r) : ¬Clash r.a r.g r.d 1 4 6 u :=
  cut r 1 4 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_10_z_6s (r : Model) (z : Fin 11) (b0 : q6797 r) : ¬Clash r.a r.g r.d 4 10 z 6 :=
  cut r 4 10 z 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_1_z_7s (r : Model) (z : Fin 11) (b0 : q6511 r) : ¬Clash r.a r.g r.d 0 1 z 7 :=
  cut r 0 1 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_z_7s (r : Model) (z : Fin 11) (b0 : q6741 r) : ¬Clash r.a r.g r.d 2 1 z 7 :=
  cut r 2 1 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_z_7s (r : Model) (z : Fin 11) (b0 : q6618 r) : ¬Clash r.a r.g r.d 4 1 z 7 :=
  cut r 4 1 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_7_us (r : Model) (u : Fin 11) (b0 : q6514 r) : ¬Clash r.a r.g r.d 1 0 7 u :=
  cut r 1 0 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_7_us (r : Model) (u : Fin 11) (b0 : q6740 r) : ¬Clash r.a r.g r.d 1 2 7 u :=
  cut r 1 2 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_7_us (r : Model) (u : Fin 11) (b0 : q6616 r) : ¬Clash r.a r.g r.d 1 4 7 u :=
  cut r 1 4 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_z_8s (r : Model) (z : Fin 11) (b0 : q6517 r) : ¬Clash r.a r.g r.d 0 1 z 8 :=
  cut r 0 1 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_z_8s (r : Model) (z : Fin 11) (b0 : q6752 r) : ¬Clash r.a r.g r.d 2 1 z 8 :=
  cut r 2 1 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_z_8s (r : Model) (z : Fin 11) (b0 : q6649 r) : ¬Clash r.a r.g r.d 4 1 z 8 :=
  cut r 4 1 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_8_us (r : Model) (u : Fin 11) (b0 : q6520 r) : ¬Clash r.a r.g r.d 1 0 8 u :=
  cut r 1 0 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_8_us (r : Model) (u : Fin 11) (b0 : q6751 r) : ¬Clash r.a r.g r.d 1 2 8 u :=
  cut r 1 2 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_8_us (r : Model) (u : Fin 11) (b0 : q6647 r) : ¬Clash r.a r.g r.d 1 4 8 u :=
  cut r 1 4 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_z_9s (r : Model) (z : Fin 11) (b0 : q6523 r) : ¬Clash r.a r.g r.d 0 1 z 9 :=
  cut r 0 1 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_1_z_9s (r : Model) (z : Fin 11) (b0 : q6764 r) : ¬Clash r.a r.g r.d 2 1 z 9 :=
  cut r 2 1 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_1_z_9s (r : Model) (z : Fin 11) (b0 : q6677 r) : ¬Clash r.a r.g r.d 4 1 z 9 :=
  cut r 4 1 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_0_9_us (r : Model) (u : Fin 11) (b0 : q6526 r) : ¬Clash r.a r.g r.d 1 0 9 u :=
  cut r 1 0 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_2_9_us (r : Model) (u : Fin 11) (b0 : q6763 r) : ¬Clash r.a r.g r.d 1 2 9 u :=
  cut r 1 2 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_4_9_us (r : Model) (u : Fin 11) (b0 : q6675 r) : ¬Clash r.a r.g r.d 1 4 9 u :=
  cut r 1 4 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_1_z_10s (r : Model) (z : Fin 11) (b0 : q6529 r) : ¬Clash r.a r.g r.d 0 1 z 10 :=
  cut r 0 1 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_1_z_10s (r : Model) (z : Fin 11) (b0 : q6776 r) : ¬Clash r.a r.g r.d 2 1 z 10 :=
  cut r 2 1 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_1_z_10s (r : Model) (z : Fin 11) (b0 : q6703 r) : ¬Clash r.a r.g r.d 4 1 z 10 :=
  cut r 4 1 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_0_10_us (r : Model) (u : Fin 11) (b0 : q6532 r) : ¬Clash r.a r.g r.d 1 0 10 u :=
  cut r 1 0 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_2_10_us (r : Model) (u : Fin 11) (b0 : q6775 r) : ¬Clash r.a r.g r.d 1 2 10 u :=
  cut r 1 2 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_4_10_us (r : Model) (u : Fin 11) (b0 : q6701 r) : ¬Clash r.a r.g r.d 1 4 10 u :=
  cut r 1 4 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_7_z_10s (r : Model) (z : Fin 11) (b0 : q6714 r) : ¬Clash r.a r.g r.d 2 7 z 10 :=
  cut r 2 7 z 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_2_10_us (r : Model) (u : Fin 11) (b0 : q6716 r) : ¬Clash r.a r.g r.d 7 2 10 u :=
  cut r 7 2 10 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_8_5s (r : Model) (b0 : q6843 r) : ¬Clash r.a r.g r.d 0 3 8 5 :=
  cut r 0 3 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_5_8s (r : Model) (b0 : q6844 r) : ¬Clash r.a r.g r.d 3 0 5 8 :=
  cut r 3 0 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_8_5_us (r : Model) (u : Fin 11) (b0 : q6727 r) : ¬Clash r.a r.g r.d 3 8 5 u :=
  cut r 3 8 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_9_5s (r : Model) (b0 : q6845 r) : ¬Clash r.a r.g r.d 0 3 9 5 :=
  cut r 0 3 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_5_9s (r : Model) (b0 : q6846 r) : ¬Clash r.a r.g r.d 3 0 5 9 :=
  cut r 3 0 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_9_5_us (r : Model) (u : Fin 11) (b0 : q6728 r) : ¬Clash r.a r.g r.d 3 9 5 u :=
  cut r 3 9 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_10_5s (r : Model) (b0 : q6847 r) : ¬Clash r.a r.g r.d 0 3 10 5 :=
  cut r 0 3 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_0_5_10s (r : Model) (b0 : q6848 r) : ¬Clash r.a r.g r.d 3 0 5 10 :=
  cut r 3 0 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_4_9_5s (r : Model) (b0 : q6855 r) : ¬Clash r.a r.g r.d 0 4 9 5 :=
  cut r 0 4 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_5_9s (r : Model) (b0 : q6856 r) : ¬Clash r.a r.g r.d 4 0 5 9 :=
  cut r 4 0 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_9_5_us (r : Model) (u : Fin 11) (b0 : q6790 r) : ¬Clash r.a r.g r.d 4 9 5 u :=
  cut r 4 9 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_z_6s (r : Model) (z : Fin 11) (b0 : q6590 r) : ¬Clash r.a r.g r.d 5 1 z 6 :=
  cut r 5 1 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_6_us (r : Model) (u : Fin 11) (b0 : q6588 r) : ¬Clash r.a r.g r.d 1 5 6 u :=
  cut r 1 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_6s (r : Model) (z : Fin 11) (b0 : q6581 r) : ¬Clash r.a r.g r.d 2 3 z 6 :=
  cut r 2 3 z 6
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_us (r : Model) (u : Fin 11) (b0 : q6583 r) : ¬Clash r.a r.g r.d 3 2 6 u :=
  cut r 3 2 6 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_6_z_5s (r : Model) (z : Fin 11) (b0 : q6787 r) : ¬Clash r.a r.g r.d 4 6 z 5 :=
  cut r 4 6 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_9_5s (r : Model) (b0 : q6863 r) : ¬Clash r.a r.g r.d 0 6 9 5 :=
  cut r 0 6 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_z_6s (r : Model) (z : Fin 11) (b0 : q6864 r) : ¬Clash r.a r.g r.d 5 9 z 6 :=
  cut r 5 9 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_z_7s (r : Model) (z : Fin 11) (b0 : q6622 r) : ¬Clash r.a r.g r.d 5 1 z 7 :=
  cut r 5 1 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_7_us (r : Model) (u : Fin 11) (b0 : q6620 r) : ¬Clash r.a r.g r.d 1 5 7 u :=
  cut r 1 5 7 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_7s (r : Model) (z : Fin 11) (b0 : q6613 r) : ¬Clash r.a r.g r.d 2 3 z 7 :=
  cut r 2 3 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_7_us (r : Model) (u : Fin 11) (b0 : q6615 r) : ¬Clash r.a r.g r.d 3 2 7 u :=
  cut r 3 2 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_9_5s (r : Model) (b0 : q6872 r) : ¬Clash r.a r.g r.d 0 7 9 5 :=
  cut r 0 7 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_z_7s (r : Model) (z : Fin 11) (b0 : q6873 r) : ¬Clash r.a r.g r.d 5 9 z 7 :=
  cut r 5 9 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_10_5s (r : Model) (b0 : q6874 r) : ¬Clash r.a r.g r.d 0 7 10 5 :=
  cut r 0 7 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_10_z_7s (r : Model) (z : Fin 11) (b0 : q6875 r) : ¬Clash r.a r.g r.d 5 10 z 7 :=
  cut r 5 10 z 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut5_1_z_8s (r : Model) (z : Fin 11) (b0 : q6653 r) : ¬Clash r.a r.g r.d 5 1 z 8 :=
  cut r 5 1 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_8_us (r : Model) (u : Fin 11) (b0 : q6651 r) : ¬Clash r.a r.g r.d 1 5 8 u :=
  cut r 1 5 8 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_9_5s (r : Model) (b0 : q6882 r) : ¬Clash r.a r.g r.d 0 8 9 5 :=
  cut r 0 8 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_z_8s (r : Model) (z : Fin 11) (b0 : q6666 r) : ¬Clash r.a r.g r.d 2 9 z 8 :=
  cut r 2 9 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_9_z_8s (r : Model) (z : Fin 11) (b0 : q6883 r) : ¬Clash r.a r.g r.d 5 9 z 8 :=
  cut r 5 9 z 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_z_9s (r : Model) (z : Fin 11) (b0 : q6681 r) : ¬Clash r.a r.g r.d 5 1 z 9 :=
  cut r 5 1 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_9_us (r : Model) (u : Fin 11) (b0 : q6679 r) : ¬Clash r.a r.g r.d 1 5 9 u :=
  cut r 1 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_4_z_9s (r : Model) (z : Fin 11) (b0 : q6814 r) : ¬Clash r.a r.g r.d 5 4 z 9 :=
  cut r 5 4 z 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_5_9_us (r : Model) (u : Fin 11) (b0 : q6813 r) : ¬Clash r.a r.g r.d 4 5 9 u :=
  cut r 4 5 9 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_9_z_5s (r : Model) (z : Fin 11) (b0 : q6790 r) : ¬Clash r.a r.g r.d 4 9 z 5 :=
  cut r 4 9 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_10s (r : Model) (z : Fin 11) (b0 : q6698 r) : ¬Clash r.a r.g r.d 2 3 z 10 :=
  cut r 2 3 z 10
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_3_z_10s (r : Model) (z : Fin 11) (b0 : q6780 r) : ¬Clash r.a r.g r.d 5 3 z 10 :=
  cut r 5 3 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_us (r : Model) (u : Fin 11) (b0 : q6700 r) : ¬Clash r.a r.g r.d 3 2 10 u :=
  cut r 3 2 10 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_5_10_us (r : Model) (u : Fin 11) (b0 : q6779 r) : ¬Clash r.a r.g r.d 3 5 10 u :=
  cut r 3 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_z_10s (r : Model) (z : Fin 11) (b0 : q6822 r) : ¬Clash r.a r.g r.d 5 4 z 10 :=
  cut r 5 4 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_5_10_us (r : Model) (u : Fin 11) (b0 : q6821 r) : ¬Clash r.a r.g r.d 4 5 10 u :=
  cut r 4 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_10_z_5s (r : Model) (z : Fin 11) (b0 : q6791 r) : ¬Clash r.a r.g r.d 4 10 z 5 :=
  cut r 4 10 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_3_9_6s (r : Model) (b0 : q6918 r) : ¬Clash r.a r.g r.d 0 3 9 6 :=
  cut r 0 3 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_9s (r : Model) (b0 : q6919 r) : ¬Clash r.a r.g r.d 3 0 6 9 :=
  cut r 3 0 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_9_6_us (r : Model) (u : Fin 11) (b0 : q6738 r) : ¬Clash r.a r.g r.d 3 9 6 u :=
  cut r 3 9 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_10_6s (r : Model) (b0 : q6920 r) : ¬Clash r.a r.g r.d 0 3 10 6 :=
  cut r 0 3 10 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_0_6_10s (r : Model) (b0 : q6921 r) : ¬Clash r.a r.g r.d 3 0 6 10 :=
  cut r 3 0 6 10
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_10_6_us (r : Model) (u : Fin 11) (b0 : q6739 r) : ¬Clash r.a r.g r.d 3 10 6 u :=
  cut r 3 10 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_4_8_6s (r : Model) (b0 : q6924 r) : ¬Clash r.a r.g r.d 0 4 8 6 :=
  cut r 0 4 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_6_8s (r : Model) (b0 : q6925 r) : ¬Clash r.a r.g r.d 4 0 6 8 :=
  cut r 4 0 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut1_6_5_us (r : Model) (u : Fin 11) (b0 : q6557 r) : ¬Clash r.a r.g r.d 1 6 5 u :=
  cut r 1 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_6_5_us (r : Model) (u : Fin 11) (b0 : q6725 r) : ¬Clash r.a r.g r.d 3 6 5 u :=
  cut r 3 6 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_10_6s (r : Model) (b0 : q6936 r) : ¬Clash r.a r.g r.d 0 5 10 6 :=
  cut r 0 5 10 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_0_6_10s (r : Model) (b0 : q6937 r) : ¬Clash r.a r.g r.d 5 0 6 10 :=
  cut r 5 0 6 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_6_us (r : Model) (u : Fin 11) (b0 : q6866 r) : ¬Clash r.a r.g r.d 5 10 6 u :=
  cut r 5 10 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_1_z_7s (r : Model) (z : Fin 11) (b0 : q6626 r) : ¬Clash r.a r.g r.d 6 1 z 7 :=
  cut r 6 1 z 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_7_us (r : Model) (u : Fin 11) (b0 : q6624 r) : ¬Clash r.a r.g r.d 1 6 7 u :=
  cut r 1 6 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_z_8s (r : Model) (z : Fin 11) (b0 : q6657 r) : ¬Clash r.a r.g r.d 6 1 z 8 :=
  cut r 6 1 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_8_us (r : Model) (u : Fin 11) (b0 : q6655 r) : ¬Clash r.a r.g r.d 1 6 8 u :=
  cut r 1 6 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_8s (r : Model) (z : Fin 11) (b0 : q6644 r) : ¬Clash r.a r.g r.d 2 3 z 8 :=
  cut r 2 3 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_8_us (r : Model) (u : Fin 11) (b0 : q6646 r) : ¬Clash r.a r.g r.d 3 2 8 u :=
  cut r 3 2 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_9_6s (r : Model) (b0 : q6947 r) : ¬Clash r.a r.g r.d 0 8 9 6 :=
  cut r 0 8 9 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_6s (r : Model) (b0 : q6949 r) : ¬Clash r.a r.g r.d 0 8 10 6 :=
  cut r 0 8 10 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_10_z_8s (r : Model) (z : Fin 11) (b0 : q6950 r) : ¬Clash r.a r.g r.d 6 10 z 8 :=
  cut r 6 10 z 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut6_1_z_9s (r : Model) (z : Fin 11) (b0 : q6685 r) : ¬Clash r.a r.g r.d 6 1 z 9 :=
  cut r 6 1 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_9_us (r : Model) (u : Fin 11) (b0 : q6683 r) : ¬Clash r.a r.g r.d 1 6 9 u :=
  cut r 1 6 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_5_6s (r : Model) (b0 : q6886 r) : ¬Clash r.a r.g r.d 0 9 5 6 :=
  cut r 0 9 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_5_z_9s (r : Model) (z : Fin 11) (b0 : q6888 r) : ¬Clash r.a r.g r.d 6 5 z 9 :=
  cut r 6 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_6_9_us (r : Model) (u : Fin 11) (b0 : q6887 r) : ¬Clash r.a r.g r.d 5 6 9 u :=
  cut r 5 6 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_7_6s (r : Model) (b0 : q6951 r) : ¬Clash r.a r.g r.d 0 9 7 6 :=
  cut r 0 9 7 6
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_7_z_9s (r : Model) (z : Fin 11) (b0 : q6952 r) : ¬Clash r.a r.g r.d 6 7 z 9 :=
  cut r 6 7 z 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_6_9_us (r : Model) (u : Fin 11) (b0 : q6953 r) : ¬Clash r.a r.g r.d 7 6 9 u :=
  cut r 7 6 9 u
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_3_z_10s (r : Model) (z : Fin 11) (b0 : q6782 r) : ¬Clash r.a r.g r.d 6 3 z 10 :=
  cut r 6 3 z 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_6_10_us (r : Model) (u : Fin 11) (b0 : q6781 r) : ¬Clash r.a r.g r.d 3 6 10 u :=
  cut r 3 6 10 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_3_7_us (r : Model) (u : Fin 11) (b0 : q6743 r) : ¬Clash r.a r.g r.d 4 3 7 u :=
  cut r 4 3 7 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_z_7s (r : Model) (z : Fin 11) (b0 : q6742 r) : ¬Clash r.a r.g r.d 3 4 z 7 :=
  cut r 3 4 z 7
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_5_us (r : Model) (u : Fin 11) (b0 : q6562 r) : ¬Clash r.a r.g r.d 1 7 5 u :=
  cut r 1 7 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_10_7s (r : Model) (b0 : q6987 r) : ¬Clash r.a r.g r.d 0 5 10 7 :=
  cut r 0 5 10 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_0_7_10s (r : Model) (b0 : q6988 r) : ¬Clash r.a r.g r.d 5 0 7 10 :=
  cut r 5 0 7 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_7_us (r : Model) (u : Fin 11) (b0 : q6875 r) : ¬Clash r.a r.g r.d 5 10 7 u :=
  cut r 5 10 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut1_7_6_us (r : Model) (u : Fin 11) (b0 : q6594 r) : ¬Clash r.a r.g r.d 1 7 6 u :=
  cut r 1 7 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_1_z_8s (r : Model) (z : Fin 11) (b0 : q6661 r) : ¬Clash r.a r.g r.d 7 1 z 8 :=
  cut r 7 1 z 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_8_us (r : Model) (u : Fin 11) (b0 : q6659 r) : ¬Clash r.a r.g r.d 1 7 8 u :=
  cut r 1 7 8 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_8_10_7s (r : Model) (b0 : q6996 r) : ¬Clash r.a r.g r.d 0 8 10 7 :=
  cut r 0 8 10 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_1_z_9s (r : Model) (z : Fin 11) (b0 : q6689 r) : ¬Clash r.a r.g r.d 7 1 z 9 :=
  cut r 7 1 z 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_7_9_us (r : Model) (u : Fin 11) (b0 : q6687 r) : ¬Clash r.a r.g r.d 1 7 9 u :=
  cut r 1 7 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_9_5_7s (r : Model) (b0 : q6889 r) : ¬Clash r.a r.g r.d 0 9 5 7 :=
  cut r 0 9 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_10_6_7s (r : Model) (b0 : q6958 r) : ¬Clash r.a r.g r.d 0 10 6 7 :=
  cut r 0 10 6 7
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut7_6_z_10s (r : Model) (z : Fin 11) (b0 : q6960 r) : ¬Clash r.a r.g r.d 7 6 z 10 :=
  cut r 7 6 z 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_7_10_us (r : Model) (u : Fin 11) (b0 : q6959 r) : ¬Clash r.a r.g r.d 6 7 10 u :=
  cut r 6 7 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_3_8_us (r : Model) (u : Fin 11) (b0 : q6754 r) : ¬Clash r.a r.g r.d 4 3 8 u :=
  cut r 4 3 8 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_z_8s (r : Model) (z : Fin 11) (b0 : q6753 r) : ¬Clash r.a r.g r.d 3 4 z 8 :=
  cut r 3 4 z 8
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_6_8s (r : Model) (b0 : q6924 r) : ¬Clash r.a r.g r.d 0 4 6 8 :=
  cut r 0 4 6 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_8_6s (r : Model) (b0 : q6925 r) : ¬Clash r.a r.g r.d 4 0 8 6 :=
  cut r 4 0 8 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut4_8_5_us (r : Model) (u : Fin 11) (b0 : q6789 r) : ¬Clash r.a r.g r.d 4 8 5 u :=
  cut r 4 8 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_9_8s (r : Model) (b0 : q7013 r) : ¬Clash r.a r.g r.d 0 5 9 8 :=
  cut r 0 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_8_9s (r : Model) (b0 : q7014 r) : ¬Clash r.a r.g r.d 5 0 8 9 :=
  cut r 5 0 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_10_8s (r : Model) (b0 : q7015 r) : ¬Clash r.a r.g r.d 0 5 10 8 :=
  cut r 0 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_0_8_10s (r : Model) (b0 : q7016 r) : ¬Clash r.a r.g r.d 5 0 8 10 :=
  cut r 5 0 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_10_8_us (r : Model) (u : Fin 11) (b0 : q6885 r) : ¬Clash r.a r.g r.d 5 10 8 u :=
  cut r 5 10 8 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut3_8_6_us (r : Model) (u : Fin 11) (b0 : q6737 r) : ¬Clash r.a r.g r.d 3 8 6 u :=
  cut r 3 8 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_7_us (r : Model) (u : Fin 11) (b0 : q6748 r) : ¬Clash r.a r.g r.d 3 8 7 u :=
  cut r 3 8 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_9_8s (r : Model) (b0 : q7021 r) : ¬Clash r.a r.g r.d 0 7 9 8 :=
  cut r 0 7 9 8
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_8_9_us (r : Model) (u : Fin 11) (b0 : q6691 r) : ¬Clash r.a r.g r.d 1 8 9 u :=
  cut r 1 8 9 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_9s (r : Model) (z : Fin 11) (b0 : q6672 r) : ¬Clash r.a r.g r.d 2 3 z 9 :=
  cut r 2 3 z 9
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_us (r : Model) (u : Fin 11) (b0 : q6674 r) : ¬Clash r.a r.g r.d 3 2 9 u :=
  cut r 3 2 9 u
    (fun _ _ hz eb => (b0).2.2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_4_6_9s (r : Model) (b0 : q6926 r) : ¬Clash r.a r.g r.d 0 4 6 9 :=
  cut r 0 4 6 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_9_6s (r : Model) (b0 : q6927 r) : ¬Clash r.a r.g r.d 4 0 9 6 :=
  cut r 4 0 9 6
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_4_7_9s (r : Model) (b0 : q6979 r) : ¬Clash r.a r.g r.d 0 4 7 9 :=
  cut r 0 4 7 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_0_9_7s (r : Model) (b0 : q6980 r) : ¬Clash r.a r.g r.d 4 0 9 7 :=
  cut r 4 0 9 7
    (fun _ _ hz eb => (b0).2.2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_6_9s (r : Model) (b0 : q6934 r) : ¬Clash r.a r.g r.d 0 5 6 9 :=
  cut r 0 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_9_6s (r : Model) (b0 : q6935 r) : ¬Clash r.a r.g r.d 5 0 9 6 :=
  cut r 5 0 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_6_5_9s (r : Model) (b0 : q6863 r) : ¬Clash r.a r.g r.d 0 6 5 9 :=
  cut r 0 6 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_6_10_9s (r : Model) (b0 : q7033 r) : ¬Clash r.a r.g r.d 0 6 10 9 :=
  cut r 0 6 10 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_0_9_10s (r : Model) (b0 : q7034 r) : ¬Clash r.a r.g r.d 6 0 9 10 :=
  cut r 6 0 9 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_10_9_us (r : Model) (u : Fin 11) (b0 : q6957 r) : ¬Clash r.a r.g r.d 6 10 9 u :=
  cut r 6 10 9 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_7_5_9s (r : Model) (b0 : q6872 r) : ¬Clash r.a r.g r.d 0 7 5 9 :=
  cut r 0 7 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_6_9s (r : Model) (b0 : q6940 r) : ¬Clash r.a r.g r.d 0 7 6 9 :=
  cut r 0 7 6 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_9_7_us (r : Model) (u : Fin 11) (b0 : q6941 r) : ¬Clash r.a r.g r.d 6 9 7 u :=
  cut r 6 9 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_8_9s (r : Model) (b0 : q7021 r) : ¬Clash r.a r.g r.d 0 7 8 9 :=
  cut r 0 7 8 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_7_10_9s (r : Model) (b0 : q7035 r) : ¬Clash r.a r.g r.d 0 7 10 9 :=
  cut r 0 7 10 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_8_7_9s (r : Model) (b0 : q6995 r) : ¬Clash r.a r.g r.d 0 8 7 9 :=
  cut r 0 8 7 9
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_6_10s (r : Model) (b0 : q6936 r) : ¬Clash r.a r.g r.d 0 5 6 10 :=
  cut r 0 5 6 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_0_10_6s (r : Model) (b0 : q6937 r) : ¬Clash r.a r.g r.d 5 0 10 6 :=
  cut r 5 0 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_6_10_us (r : Model) (u : Fin 11) (b0 : q6897 r) : ¬Clash r.a r.g r.d 5 6 10 u :=
  cut r 5 6 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_5_z_10s (r : Model) (z : Fin 11) (b0 : q6898 r) : ¬Clash r.a r.g r.d 6 5 z 10 :=
  cut r 6 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_5_7_10s (r : Model) (b0 : q6987 r) : ¬Clash r.a r.g r.d 0 5 7 10 :=
  cut r 0 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_0_10_7s (r : Model) (b0 : q6988 r) : ¬Clash r.a r.g r.d 5 0 10 7 :=
  cut r 5 0 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_7_10_us (r : Model) (u : Fin 11) (b0 : q6900 r) : ¬Clash r.a r.g r.d 5 7 10 u :=
  cut r 5 7 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut7_5_z_10s (r : Model) (z : Fin 11) (b0 : q6901 r) : ¬Clash r.a r.g r.d 7 5 z 10 :=
  cut r 7 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_5_9_10s (r : Model) (b0 : q7031 r) : ¬Clash r.a r.g r.d 0 5 9 10 :=
  cut r 0 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_0_10_9s (r : Model) (b0 : q7032 r) : ¬Clash r.a r.g r.d 5 0 10 9 :=
  cut r 5 0 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => (b0).2.2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_6_us (r : Model) (u : Fin 11) (b0 : q6609 r) : ¬Clash r.a r.g r.d 1 10 6 u :=
  cut r 1 10 6 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_6_5_10s (r : Model) (b0 : q6865 r) : ¬Clash r.a r.g r.d 0 6 5 10 :=
  cut r 0 6 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_6_9_10s (r : Model) (b0 : q7033 r) : ¬Clash r.a r.g r.d 0 6 9 10 :=
  cut r 0 6 9 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_0_10_9s (r : Model) (b0 : q7034 r) : ¬Clash r.a r.g r.d 6 0 10 9 :=
  cut r 6 0 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => (b0).1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_9_10_us (r : Model) (u : Fin 11) (b0 : q6964 r) : ¬Clash r.a r.g r.d 6 9 10 u :=
  cut r 6 9 10 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)

theorem cut1_10_7_us (r : Model) (u : Fin 11) (b0 : q6640 r) : ¬Clash r.a r.g r.d 1 10 7 u :=
  cut r 1 10 7 u
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_7_5_10s (r : Model) (b0 : q6874 r) : ¬Clash r.a r.g r.d 0 7 5 10 :=
  cut r 0 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut0_7_6_10s (r : Model) (b0 : q6942 r) : ¬Clash r.a r.g r.d 0 7 6 10 :=
  cut r 0 7 6 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_10_7_us (r : Model) (u : Fin 11) (b0 : q6943 r) : ¬Clash r.a r.g r.d 6 10 7 u :=
  cut r 6 10 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => (b0).2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut0_8_7_10s (r : Model) (b0 : q6996 r) : ¬Clash r.a r.g r.d 0 8 7 10 :=
  cut r 0 8 7 10
    (fun _ _ hz eb => (b0).2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_9_z_8s (r : Model) (z : Fin 11) (b0 : q6761 r) : ¬Clash r.a r.g r.d 3 9 z 8 :=
  cut r 3 9 z 8
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_10_z_9s (r : Model) (z : Fin 11) (b0 : q6774 r) : ¬Clash r.a r.g r.d 3 10 z 9 :=
  cut r 3 10 z 9
    (fun _ _ hz eb => (b0).2.2.2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).2.1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => (b0).1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
end ElevenFiveSAT
