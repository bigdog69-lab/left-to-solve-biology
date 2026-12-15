import ElevenFiveExtraLemmas
namespace ElevenFiveSAT
open Eleven

theorem cut2_5_9_8p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 9 8 :=
  cut r 2 5 9 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_8_9p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 8 9 :=
  cut r 5 2 8 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_10_8p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 10 8 :=
  cut r 2 5 10 8
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_2_8_10p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 8 10 :=
  cut r 5 2 8 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_6_7_8p (r : Model) (b0 : ¬q916 r) (b1 : ¬q919 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 7 8 :=
  cut r 2 6 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_8_7p (r : Model) (b0 : ¬q467 r) (b1 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 8 7 :=
  cut r 6 2 8 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_9_8p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 9 8 :=
  cut r 2 6 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_8_9p (r : Model) (b0 : ¬q465 r) (b1 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 8 9 :=
  cut r 6 2 8 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_10_8p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q919 r) : ¬Clash r.a r.g r.d 2 6 10 8 :=
  cut r 2 6 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_8_10p (r : Model) (b0 : ¬q465 r) (b1 : ¬q467 r) : ¬Clash r.a r.g r.d 6 2 8 10 :=
  cut r 6 2 8 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_7_6_8p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1017 r) (b2 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 6 8 :=
  cut r 2 7 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_5_8p (r : Model) (b0 : ¬q1173 r) (b1 : ¬q1174 r) (b2 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 5 8 :=
  cut r 2 9 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_9_7_8p (r : Model) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1176 r) : ¬Clash r.a r.g r.d 2 9 7 8 :=
  cut r 2 9 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_10_5_8p (r : Model) (b0 : ¬q1228 r) (b1 : ¬q1229 r) (b2 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 5 8 :=
  cut r 2 10 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_6_8p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1229 r) (b2 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 6 8 :=
  cut r 2 10 6 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_7_8p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1231 r) : ¬Clash r.a r.g r.d 2 10 7 8 :=
  cut r 2 10 7 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_9_8p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1229 r) : ¬Clash r.a r.g r.d 2 10 9 8 :=
  cut r 2 10 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_0_10_9p (r : Model) (b0 : ¬q72 r) (b1 : ¬q74 r) (b2 : ¬q76 r) (b3 : ¬q78 r) : ¬Clash r.a r.g r.d 2 0 10 9 :=
  cut r 2 0 10 9
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut0_2_9_10p (r : Model) (b0 : ¬q380 r) (b1 : ¬q383 r) (b2 : ¬q386 r) (b3 : ¬q389 r) : ¬Clash r.a r.g r.d 0 2 9 10 :=
  cut r 0 2 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_3_5_9p (r : Model) (b0 : ¬q554 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 5 9 :=
  cut r 2 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_5p (r : Model) (b0 : ¬q422 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 9 5 :=
  cut r 3 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_6_9p (r : Model) (b0 : ¬q553 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 6 9 :=
  cut r 2 3 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_6p (r : Model) (b0 : ¬q421 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 9 6 :=
  cut r 3 2 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_7_9p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 7 9 :=
  cut r 2 3 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_7p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 9 7 :=
  cut r 3 2 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_8_9p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 8 9 :=
  cut r 2 3 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_8p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 9 8 :=
  cut r 3 2 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_10_9p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) : ¬Clash r.a r.g r.d 2 3 10 9 :=
  cut r 2 3 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut3_2_9_10p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) : ¬Clash r.a r.g r.d 3 2 9 10 :=
  cut r 3 2 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_4_5_9p (r : Model) (b0 : ¬q686 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 5 9 :=
  cut r 2 4 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_5p (r : Model) (b0 : ¬q439 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 9 5 :=
  cut r 4 2 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_6_9p (r : Model) (b0 : ¬q685 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 6 9 :=
  cut r 2 4 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_6p (r : Model) (b0 : ¬q438 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 9 6 :=
  cut r 4 2 9 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_7_9p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q688 r) (b3 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 7 9 :=
  cut r 2 4 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_7p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q441 r) (b3 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 9 7 :=
  cut r 4 2 9 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_8_9p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q690 r) : ¬Clash r.a r.g r.d 2 4 8 9 :=
  cut r 2 4 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_2_9_8p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q443 r) : ¬Clash r.a r.g r.d 4 2 9 8 :=
  cut r 4 2 9 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_4_10_9p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q688 r) : ¬Clash r.a r.g r.d 2 4 10 9 :=
  cut r 2 4 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut4_2_9_10p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q441 r) : ¬Clash r.a r.g r.d 4 2 9 10 :=
  cut r 4 2 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_5_6_9p (r : Model) (b0 : ¬q808 r) (b1 : ¬q809 r) (b2 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 6 9 :=
  cut r 2 5 6 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_9_6p (r : Model) (b0 : ¬q453 r) (b1 : ¬q454 r) (b2 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 9 6 :=
  cut r 5 2 9 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_7_9p (r : Model) (b0 : ¬q807 r) (b1 : ¬q809 r) (b2 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 7 9 :=
  cut r 2 5 7 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_9_7p (r : Model) (b0 : ¬q452 r) (b1 : ¬q454 r) (b2 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 9 7 :=
  cut r 5 2 9 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_8_9p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q811 r) : ¬Clash r.a r.g r.d 2 5 8 9 :=
  cut r 2 5 8 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_2_9_8p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q456 r) : ¬Clash r.a r.g r.d 5 2 9 8 :=
  cut r 5 2 9 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_5_10_9p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) : ¬Clash r.a r.g r.d 2 5 10 9 :=
  cut r 2 5 10 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut5_2_9_10p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) : ¬Clash r.a r.g r.d 5 2 9 10 :=
  cut r 5 2 9 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_6_7_9p (r : Model) (b0 : ¬q916 r) (b1 : ¬q918 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 7 9 :=
  cut r 2 6 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_9_7p (r : Model) (b0 : ¬q466 r) (b1 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 9 7 :=
  cut r 6 2 9 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_8_9p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q920 r) : ¬Clash r.a r.g r.d 2 6 8 9 :=
  cut r 2 6 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_2_9_8p (r : Model) (b0 : ¬q465 r) (b1 : ¬q468 r) : ¬Clash r.a r.g r.d 6 2 9 8 :=
  cut r 6 2 9 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_6_10_9p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q918 r) : ¬Clash r.a r.g r.d 2 6 10 9 :=
  cut r 2 6 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut6_2_9_10p (r : Model) (b0 : ¬q465 r) (b1 : ¬q466 r) : ¬Clash r.a r.g r.d 6 2 9 10 :=
  cut r 6 2 9 10
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_7_5_9p (r : Model) (b0 : ¬q1015 r) (b1 : ¬q1016 r) (b2 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 5 9 :=
  cut r 2 7 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_6_9p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1016 r) (b2 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 6 9 :=
  cut r 2 7 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_8_9p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1018 r) : ¬Clash r.a r.g r.d 2 7 8 9 :=
  cut r 2 7 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut7_2_9_8p (r : Model) (b0 : ¬q479 r) : ¬Clash r.a r.g r.d 7 2 9 8 :=
  cut r 7 2 9 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_7_10_9p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1016 r) : ¬Clash r.a r.g r.d 2 7 10 9 :=
  cut r 2 7 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut7_2_9_10p (r : Model) (b0 : ¬q477 r) : ¬Clash r.a r.g r.d 7 2 9 10 :=
  cut r 7 2 9 10
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_5_9p (r : Model) (b0 : ¬q1102 r) (b1 : ¬q1103 r) (b2 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 5 9 :=
  cut r 2 8 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_6_9p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1103 r) (b2 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 6 9 :=
  cut r 2 8 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_7_9p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1105 r) : ¬Clash r.a r.g r.d 2 8 7 9 :=
  cut r 2 8 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_8_10_9p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1103 r) : ¬Clash r.a r.g r.d 2 8 10 9 :=
  cut r 2 8 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut8_2_9_10p (r : Model)  : ¬Clash r.a r.g r.d 8 2 9 10 :=
  cut r 8 2 9 10
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut2_10_5_9p (r : Model) (b0 : ¬q1228 r) (b1 : ¬q1229 r) (b2 : ¬q1230 r) : ¬Clash r.a r.g r.d 2 10 5 9 :=
  cut r 2 10 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_6_9p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1229 r) (b2 : ¬q1230 r) : ¬Clash r.a r.g r.d 2 10 6 9 :=
  cut r 2 10 6 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_7_9p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1230 r) : ¬Clash r.a r.g r.d 2 10 7 9 :=
  cut r 2 10 7 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_10_8_9p (r : Model) (b0 : ¬q1227 r) (b1 : ¬q1228 r) (b2 : ¬q1229 r) : ¬Clash r.a r.g r.d 2 10 8 9 :=
  cut r 2 10 8 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)

theorem cut2_3_5_10p (r : Model) (b0 : ¬q554 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 5 10 :=
  cut r 2 3 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_5p (r : Model) (b0 : ¬q422 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 10 5 :=
  cut r 3 2 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_6_10p (r : Model) (b0 : ¬q553 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 6 10 :=
  cut r 2 3 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_6p (r : Model) (b0 : ¬q421 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 10 6 :=
  cut r 3 2 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_7_10p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 7 10 :=
  cut r 2 3 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_7p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 10 7 :=
  cut r 3 2 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_8_10p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 8 10 :=
  cut r 2 3 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_8p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 10 8 :=
  cut r 3 2 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_9_10p (r : Model) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) : ¬Clash r.a r.g r.d 2 3 9 10 :=
  cut r 2 3 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_10_9p (r : Model) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) : ¬Clash r.a r.g r.d 3 2 10 9 :=
  cut r 3 2 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_5_10p (r : Model) (b0 : ¬q686 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q689 r) : ¬Clash r.a r.g r.d 2 4 5 10 :=
  cut r 2 4 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_10_5p (r : Model) (b0 : ¬q439 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q442 r) : ¬Clash r.a r.g r.d 4 2 10 5 :=
  cut r 4 2 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_5_10_up (r : Model) (u : Fin 11) (b0 : ¬q831 r) (b1 : ¬q832 r) (b2 : ¬q833 r) (b3 : ¬q834 r) : ¬Clash r.a r.g r.d 4 5 10 u :=
  cut r 4 5 10 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut5_4_z_10p (r : Model) (z : Fin 11) (b0 : ¬q713 r) (b1 : ¬q714 r) (b2 : ¬q715 r) (b3 : ¬q716 r) : ¬Clash r.a r.g r.d 5 4 z 10 :=
  cut r 5 4 z 10
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_4_6_10p (r : Model) (b0 : ¬q685 r) (b1 : ¬q687 r) (b2 : ¬q688 r) (b3 : ¬q689 r) : ¬Clash r.a r.g r.d 2 4 6 10 :=
  cut r 2 4 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_10_6p (r : Model) (b0 : ¬q438 r) (b1 : ¬q440 r) (b2 : ¬q441 r) (b3 : ¬q442 r) : ¬Clash r.a r.g r.d 4 2 10 6 :=
  cut r 4 2 10 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_7_10p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q688 r) (b3 : ¬q689 r) : ¬Clash r.a r.g r.d 2 4 7 10 :=
  cut r 2 4 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_10_7p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q441 r) (b3 : ¬q442 r) : ¬Clash r.a r.g r.d 4 2 10 7 :=
  cut r 4 2 10 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_8_10p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q689 r) : ¬Clash r.a r.g r.d 2 4 8 10 :=
  cut r 2 4 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_10_8p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q442 r) : ¬Clash r.a r.g r.d 4 2 10 8 :=
  cut r 4 2 10 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_4_9_10p (r : Model) (b0 : ¬q685 r) (b1 : ¬q686 r) (b2 : ¬q687 r) (b3 : ¬q688 r) : ¬Clash r.a r.g r.d 2 4 9 10 :=
  cut r 2 4 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut4_2_10_9p (r : Model) (b0 : ¬q438 r) (b1 : ¬q439 r) (b2 : ¬q440 r) (b3 : ¬q441 r) : ¬Clash r.a r.g r.d 4 2 10 9 :=
  cut r 4 2 10 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_6_10p (r : Model) (b0 : ¬q808 r) (b1 : ¬q809 r) (b2 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 6 10 :=
  cut r 2 5 6 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_6p (r : Model) (b0 : ¬q453 r) (b1 : ¬q454 r) (b2 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 10 6 :=
  cut r 5 2 10 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_7_10p (r : Model) (b0 : ¬q807 r) (b1 : ¬q809 r) (b2 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 7 10 :=
  cut r 2 5 7 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_7p (r : Model) (b0 : ¬q452 r) (b1 : ¬q454 r) (b2 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 10 7 :=
  cut r 5 2 10 7
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_8_10p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q810 r) : ¬Clash r.a r.g r.d 2 5 8 10 :=
  cut r 2 5 8 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_8p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q455 r) : ¬Clash r.a r.g r.d 5 2 10 8 :=
  cut r 5 2 10 8
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_5_9_10p (r : Model) (b0 : ¬q807 r) (b1 : ¬q808 r) (b2 : ¬q809 r) : ¬Clash r.a r.g r.d 2 5 9 10 :=
  cut r 2 5 9 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut5_2_10_9p (r : Model) (b0 : ¬q452 r) (b1 : ¬q453 r) (b2 : ¬q454 r) : ¬Clash r.a r.g r.d 5 2 10 9 :=
  cut r 5 2 10 9
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_7_10p (r : Model) (b0 : ¬q916 r) (b1 : ¬q918 r) (b2 : ¬q919 r) : ¬Clash r.a r.g r.d 2 6 7 10 :=
  cut r 2 6 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_2_10_7p (r : Model) (b0 : ¬q466 r) (b1 : ¬q467 r) : ¬Clash r.a r.g r.d 6 2 10 7 :=
  cut r 6 2 10 7
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_8_10p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q919 r) : ¬Clash r.a r.g r.d 2 6 8 10 :=
  cut r 2 6 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut6_2_10_8p (r : Model) (b0 : ¬q465 r) (b1 : ¬q467 r) : ¬Clash r.a r.g r.d 6 2 10 8 :=
  cut r 6 2 10 8
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_6_9_10p (r : Model) (b0 : ¬q916 r) (b1 : ¬q917 r) (b2 : ¬q918 r) : ¬Clash r.a r.g r.d 2 6 9 10 :=
  cut r 2 6 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut6_2_10_9p (r : Model) (b0 : ¬q465 r) (b1 : ¬q466 r) : ¬Clash r.a r.g r.d 6 2 10 9 :=
  cut r 6 2 10 9
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_7_5_10p (r : Model) (b0 : ¬q1015 r) (b1 : ¬q1016 r) (b2 : ¬q1017 r) : ¬Clash r.a r.g r.d 2 7 5 10 :=
  cut r 2 7 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_7_6_10p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1016 r) (b2 : ¬q1017 r) : ¬Clash r.a r.g r.d 2 7 6 10 :=
  cut r 2 7 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_7_8_10p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1017 r) : ¬Clash r.a r.g r.d 2 7 8 10 :=
  cut r 2 7 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut7_2_10_8p (r : Model) (b0 : ¬q478 r) : ¬Clash r.a r.g r.d 7 2 10 8 :=
  cut r 7 2 10 8
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_7_9_10p (r : Model) (b0 : ¬q1014 r) (b1 : ¬q1015 r) (b2 : ¬q1016 r) : ¬Clash r.a r.g r.d 2 7 9 10 :=
  cut r 2 7 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut7_2_10_9p (r : Model) (b0 : ¬q477 r) : ¬Clash r.a r.g r.d 7 2 10 9 :=
  cut r 7 2 10 9
    (fun _ _ hz _ => nos r 5 7 (by decide) hz)
    (fun _ _ hz _ => nos r 6 7 (by decide) hz)
    (fun _ _ hz _ => nos r 7 7 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_8_5_10p (r : Model) (b0 : ¬q1102 r) (b1 : ¬q1103 r) (b2 : ¬q1104 r) : ¬Clash r.a r.g r.d 2 8 5 10 :=
  cut r 2 8 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_6_10p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1103 r) (b2 : ¬q1104 r) : ¬Clash r.a r.g r.d 2 8 6 10 :=
  cut r 2 8 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_7_10p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1104 r) : ¬Clash r.a r.g r.d 2 8 7 10 :=
  cut r 2 8 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut2_8_9_10p (r : Model) (b0 : ¬q1101 r) (b1 : ¬q1102 r) (b2 : ¬q1103 r) : ¬Clash r.a r.g r.d 2 8 9 10 :=
  cut r 2 8 9 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)

theorem cut8_2_10_9p (r : Model)  : ¬Clash r.a r.g r.d 8 2 10 9 :=
  cut r 8 2 10 9
    (fun _ _ hz _ => nos r 5 8 (by decide) hz)
    (fun _ _ hz _ => nos r 6 8 (by decide) hz)
    (fun _ _ hz _ => nos r 7 8 (by decide) hz)
    (fun _ _ hz _ => nos r 8 8 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)

theorem cut2_9_6_10p (r : Model) (b0 : ¬q1172 r) (b1 : ¬q1174 r) (b2 : ¬q1175 r) : ¬Clash r.a r.g r.d 2 9 6 10 :=
  cut r 2 9 6 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_7_10p (r : Model) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1175 r) : ¬Clash r.a r.g r.d 2 9 7 10 :=
  cut r 2 9 7 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut2_9_8_10p (r : Model) (b0 : ¬q1172 r) (b1 : ¬q1173 r) (b2 : ¬q1174 r) : ¬Clash r.a r.g r.d 2 9 8 10 :=
  cut r 2 9 8 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)

theorem cut3_0_5_up (r : Model) (u : Fin 11) (b0 : ¬q103 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 5 u :=
  cut r 3 0 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_5_up (r : Model) (u : Fin 11) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) (b4 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 5 u :=
  cut r 3 1 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_5p (r : Model) (z : Fin 11) (b0 : ¬q518 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 z 5 :=
  cut r 0 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_5p (r : Model) (z : Fin 11) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) (b4 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z 5 :=
  cut r 1 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_up (r : Model) (u : Fin 11) (b0 : ¬q101 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 6 u :=
  cut r 3 0 6 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_6_up (r : Model) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q288 r) (b2 : ¬q289 r) (b3 : ¬q290 r) (b4 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 6 u :=
  cut r 3 1 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_6p (r : Model) (z : Fin 11) (b0 : ¬q515 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 z 6 :=
  cut r 0 3 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_6p (r : Model) (z : Fin 11) (b0 : ¬q539 r) (b1 : ¬q541 r) (b2 : ¬q542 r) (b3 : ¬q543 r) (b4 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z 6 :=
  cut r 1 3 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_7_up (r : Model) (u : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q107 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 7 u :=
  cut r 3 0 7 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q289 r) (b3 : ¬q290 r) (b4 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 7 u :=
  cut r 3 1 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_7p (r : Model) (z : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q524 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 z 7 :=
  cut r 0 3 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_7p (r : Model) (z : Fin 11) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q542 r) (b3 : ¬q543 r) (b4 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z 7 :=
  cut r 1 3 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_up (r : Model) (u : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q109 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 8 u :=
  cut r 3 0 8 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_8_up (r : Model) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q290 r) (b4 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 8 u :=
  cut r 3 1 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q527 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 z 8 :=
  cut r 0 3 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q543 r) (b4 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z 8 :=
  cut r 1 3 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q107 r) (b4 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 9 u :=
  cut r 3 0 9 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut3_1_9_up (r : Model) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q289 r) (b4 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 9 u :=
  cut r 3 1 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q524 r) (b4 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 z 9 :=
  cut r 0 3 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q542 r) (b4 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 z 9 :=
  cut r 1 3 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q101 r) (b1 : ¬q103 r) (b2 : ¬q105 r) (b3 : ¬q107 r) (b4 : ¬q109 r) : ¬Clash r.a r.g r.d 3 0 10 u :=
  cut r 3 0 10 u
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b4 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_1_10_up (r : Model) (u : Fin 11) (b0 : ¬q286 r) (b1 : ¬q287 r) (b2 : ¬q288 r) (b3 : ¬q289 r) (b4 : ¬q290 r) : ¬Clash r.a r.g r.d 3 1 10 u :=
  cut r 3 1 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q515 r) (b1 : ¬q518 r) (b2 : ¬q521 r) (b3 : ¬q524 r) (b4 : ¬q527 r) : ¬Clash r.a r.g r.d 0 3 z 10 :=
  cut r 0 3 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut1_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q539 r) (b1 : ¬q540 r) (b2 : ¬q541 r) (b3 : ¬q542 r) (b4 : ¬q543 r) : ¬Clash r.a r.g r.d 1 3 z 10 :=
  cut r 1 3 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_2_5_up (r : Model) (u : Fin 11) (b0 : ¬q422 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 5 u :=
  cut r 3 2 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_5p (r : Model) (z : Fin 11) (b0 : ¬q554 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z 5 :=
  cut r 2 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_up (r : Model) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q423 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 6 u :=
  cut r 3 2 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_6p (r : Model) (z : Fin 11) (b0 : ¬q553 r) (b1 : ¬q555 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z 6 :=
  cut r 2 3 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_7_up (r : Model) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q424 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 7 u :=
  cut r 3 2 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_7p (r : Model) (z : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q556 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z 7 :=
  cut r 2 3 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_8_up (r : Model) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q425 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 8 u :=
  cut r 3 2 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q557 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z 8 :=
  cut r 2 3 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_9_up (r : Model) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) (b4 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 9 u :=
  cut r 3 2 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) (b4 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 z 9 :=
  cut r 2 3 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_10_up (r : Model) (u : Fin 11) (b0 : ¬q421 r) (b1 : ¬q422 r) (b2 : ¬q423 r) (b3 : ¬q424 r) (b4 : ¬q425 r) : ¬Clash r.a r.g r.d 3 2 10 u :=
  cut r 3 2 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut2_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q553 r) (b1 : ¬q554 r) (b2 : ¬q555 r) (b3 : ¬q556 r) (b4 : ¬q557 r) : ¬Clash r.a r.g r.d 2 3 z 10 :=
  cut r 2 3 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_4_5_up (r : Model) (u : Fin 11) (b0 : ¬q700 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q703 r) (b4 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 5 u :=
  cut r 3 4 5 u
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_5p (r : Model) (z : Fin 11) (b0 : ¬q571 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q574 r) (b4 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z 5 :=
  cut r 4 3 z 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_6_up (r : Model) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q701 r) (b2 : ¬q702 r) (b3 : ¬q703 r) (b4 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 6 u :=
  cut r 3 4 6 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_6p (r : Model) (z : Fin 11) (b0 : ¬q570 r) (b1 : ¬q572 r) (b2 : ¬q573 r) (b3 : ¬q574 r) (b4 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z 6 :=
  cut r 4 3 z 6
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_7_up (r : Model) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q702 r) (b3 : ¬q703 r) (b4 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 7 u :=
  cut r 3 4 7 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_7p (r : Model) (z : Fin 11) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q573 r) (b3 : ¬q574 r) (b4 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z 7 :=
  cut r 4 3 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_8_up (r : Model) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q703 r) (b4 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 8 u :=
  cut r 3 4 8 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_8p (r : Model) (z : Fin 11) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q574 r) (b4 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z 8 :=
  cut r 4 3 z 8
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_9_up (r : Model) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q702 r) (b4 : ¬q704 r) : ¬Clash r.a r.g r.d 3 4 9 u :=
  cut r 3 4 9 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut4_3_z_9p (r : Model) (z : Fin 11) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q573 r) (b4 : ¬q575 r) : ¬Clash r.a r.g r.d 4 3 z 9 :=
  cut r 4 3 z 9
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_4_10_up (r : Model) (u : Fin 11) (b0 : ¬q699 r) (b1 : ¬q700 r) (b2 : ¬q701 r) (b3 : ¬q702 r) (b4 : ¬q703 r) : ¬Clash r.a r.g r.d 3 4 10 u :=
  cut r 3 4 10 u
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut4_3_z_10p (r : Model) (z : Fin 11) (b0 : ¬q570 r) (b1 : ¬q571 r) (b2 : ¬q572 r) (b3 : ¬q573 r) (b4 : ¬q574 r) : ¬Clash r.a r.g r.d 4 3 z 10 :=
  cut r 4 3 z 10
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b4 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_5_6_up (r : Model) (u : Fin 11) (b0 : ¬q820 r) (b1 : ¬q821 r) (b2 : ¬q822 r) (b3 : ¬q823 r) : ¬Clash r.a r.g r.d 3 5 6 u :=
  cut r 3 5 6 u
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_3_z_6p (r : Model) (z : Fin 11) (b0 : ¬q585 r) (b1 : ¬q586 r) (b2 : ¬q587 r) (b3 : ¬q588 r) : ¬Clash r.a r.g r.d 5 3 z 6 :=
  cut r 5 3 z 6
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut0_5_z_9p (r : Model) (z : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q781 r) (b3 : ¬q787 r) : ¬Clash r.a r.g r.d 0 5 z 9 :=
  cut r 0 5 z 9
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_0_9_up (r : Model) (u : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q159 r) (b3 : ¬q163 r) : ¬Clash r.a r.g r.d 5 0 9 u :=
  cut r 5 0 9 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_5_z_10p (r : Model) (z : Fin 11) (b0 : ¬q775 r) (b1 : ¬q778 r) (b2 : ¬q781 r) (b3 : ¬q784 r) : ¬Clash r.a r.g r.d 0 5 z 10 :=
  cut r 0 5 z 10
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut5_0_10_up (r : Model) (u : Fin 11) (b0 : ¬q155 r) (b1 : ¬q157 r) (b2 : ¬q159 r) (b3 : ¬q161 r) : ¬Clash r.a r.g r.d 5 0 10 u :=
  cut r 5 0 10 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut1_5_z_6p (r : Model) (z : Fin 11) (b0 : ¬q796 r) (b1 : ¬q797 r) (b2 : ¬q798 r) (b3 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 z 6 :=
  cut r 1 5 z 6
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_6_up (r : Model) (u : Fin 11) (b0 : ¬q318 r) (b1 : ¬q319 r) (b2 : ¬q320 r) (b3 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 6 u :=
  cut r 5 1 6 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_5_z_7p (r : Model) (z : Fin 11) (b0 : ¬q795 r) (b1 : ¬q797 r) (b2 : ¬q798 r) (b3 : ¬q799 r) : ¬Clash r.a r.g r.d 1 5 z 7 :=
  cut r 1 5 z 7
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut5_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q317 r) (b1 : ¬q319 r) (b2 : ¬q320 r) (b3 : ¬q321 r) : ¬Clash r.a r.g r.d 5 1 7 u :=
  cut r 5 1 7 u
    (fun _ _ hz _ => nos r 5 5 (by decide) hz)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_6_z_7p (r : Model) (z : Fin 11) (b0 : ¬q905 r) (b1 : ¬q907 r) (b2 : ¬q908 r) (b3 : ¬q909 r) : ¬Clash r.a r.g r.d 1 6 z 7 :=
  cut r 1 6 z 7
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut6_1_7_up (r : Model) (u : Fin 11) (b0 : ¬q331 r) (b1 : ¬q332 r) (b2 : ¬q333 r) : ¬Clash r.a r.g r.d 6 1 7 u :=
  cut r 6 1 7 u
    (fun _ _ hz _ => nos r 5 6 (by decide) hz)
    (fun _ _ hz _ => nos r 6 6 (by decide) hz)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_6_5p (r : Model) (b0 : ¬q105 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 6 5 :=
  cut r 3 0 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_5_6p (r : Model) (b0 : ¬q521 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 5 6 :=
  cut r 0 3 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_7_5p (r : Model) (b0 : ¬q103 r) (b1 : ¬q107 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 7 5 :=
  cut r 3 0 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_5_7p (r : Model) (b0 : ¬q518 r) (b1 : ¬q524 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 5 7 :=
  cut r 0 3 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_8_5p (r : Model) (b0 : ¬q103 r) (b1 : ¬q105 r) (b2 : ¬q109 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 8 5 :=
  cut r 3 0 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_5_8p (r : Model) (b0 : ¬q518 r) (b1 : ¬q521 r) (b2 : ¬q527 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 5 8 :=
  cut r 0 3 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_9_5p (r : Model) (b0 : ¬q103 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q111 r) : ¬Clash r.a r.g r.d 3 0 9 5 :=
  cut r 3 0 9 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)

theorem cut0_3_5_9p (r : Model) (b0 : ¬q518 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q530 r) : ¬Clash r.a r.g r.d 0 3 5 9 :=
  cut r 0 3 5 9
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_0_10_5p (r : Model) (b0 : ¬q103 r) (b1 : ¬q105 r) (b2 : ¬q107 r) (b3 : ¬q109 r) : ¬Clash r.a r.g r.d 3 0 10 5 :=
  cut r 3 0 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b1 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b2 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun _ _ hz eb => b3 ⟨⟨eb.2,(swap r _ _ eb.1)⟩,hz⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut0_3_5_10p (r : Model) (b0 : ¬q518 r) (b1 : ¬q521 r) (b2 : ¬q524 r) (b3 : ¬q527 r) : ¬Clash r.a r.g r.d 0 3 5 10 :=
  cut r 0 3 5 10
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)

theorem cut3_1_6_5p (r : Model) (b0 : ¬q288 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 6 5 :=
  cut r 3 1 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_5_6p (r : Model) (b0 : ¬q541 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 5 6 :=
  cut r 1 3 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_7_5p (r : Model) (b0 : ¬q287 r) (b1 : ¬q289 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 7 5 :=
  cut r 3 1 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_5_7p (r : Model) (b0 : ¬q540 r) (b1 : ¬q542 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 5 7 :=
  cut r 1 3 5 7
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_1_8_5p (r : Model) (b0 : ¬q287 r) (b1 : ¬q288 r) (b2 : ¬q290 r) (b3 : ¬q291 r) : ¬Clash r.a r.g r.d 3 1 8 5 :=
  cut r 3 1 8 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut1_3_5_8p (r : Model) (b0 : ¬q540 r) (b1 : ¬q541 r) (b2 : ¬q543 r) (b3 : ¬q544 r) : ¬Clash r.a r.g r.d 1 3 5 8 :=
  cut r 1 3 5 8
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_2_6_5p (r : Model) (b0 : ¬q423 r) (b1 : ¬q424 r) (b2 : ¬q425 r) (b3 : ¬q426 r) : ¬Clash r.a r.g r.d 3 2 6 5 :=
  cut r 3 2 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut2_3_5_6p (r : Model) (b0 : ¬q555 r) (b1 : ¬q556 r) (b2 : ¬q557 r) (b3 : ¬q558 r) : ¬Clash r.a r.g r.d 2 3 5 6 :=
  cut r 2 3 5 6
    (fun ne _ _ _ => ne rfl)
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b3 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_6_5p (r : Model) (b0 : ¬q1026 r) (b1 : ¬q1027 r) (b2 : ¬q1028 r) : ¬Clash r.a r.g r.d 3 7 6 5 :=
  cut r 3 7 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_7_10_5p (r : Model) (b0 : ¬q1025 r) (b1 : ¬q1026 r) (b2 : ¬q1027 r) : ¬Clash r.a r.g r.d 3 7 10 5 :=
  cut r 3 7 10 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun ne _ _ _ => ne rfl)

theorem cut3_8_6_5p (r : Model) (b0 : ¬q1112 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 6 5 :=
  cut r 3 8 6 5
    (fun _ ne _ _ => ne rfl)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)

theorem cut3_8_7_5p (r : Model) (b0 : ¬q1111 r) (b1 : ¬q1113 r) (b2 : ¬q1114 r) : ¬Clash r.a r.g r.d 3 8 7 5 :=
  cut r 3 8 7 5
    (fun _ ne _ _ => ne rfl)
    (fun _ _ hz eb => b0 ⟨hz,⟨eb.2,eb.1⟩⟩)
    (fun ne _ _ _ => ne rfl)
    (fun _ _ _ eb => r.q.gir _ eb.1)
    (fun _ _ hz eb => b1 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
    (fun _ _ hz eb => b2 ⟨hz,⟨eb.2,(swap r _ _ eb.1)⟩⟩)
end ElevenFiveSAT
