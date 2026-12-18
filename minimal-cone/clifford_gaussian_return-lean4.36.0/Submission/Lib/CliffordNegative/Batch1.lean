import Submission.Lib.CliffordNegative.Batch0

/-! # Upper and lower bounds through radial interval 16 of 96 -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Submission.Lib.CliffordNegative
attribute [local irreducible] Recorded Cap.valid group total

private theorem check8 : Cap.valid ⟨4256278239,-12434936719,-7207289797,-9586714954⟩ (group 8 2) := by
  decide +kernel

theorem bound10 : Recorded 10 ⟨370072276817,-12124127565,346367501697,337053506772⟩ :=
  advance bound8 check8

private theorem check10 : Cap.valid ⟨-18695400766,-41551554319,-32141437407,-28459417196⟩ (group 10 2) := by
  decide +kernel

theorem bound12 : Recorded 12 ⟨351376876051,-53675681884,314226064290,308594089576⟩ :=
  advance bound10 check10

private theorem check12 : Cap.valid ⟨-65365349064,-89835131954,-74634172838,-55664397930⟩ (group 12 2) := by
  decide +kernel

theorem bound14 : Recorded 14 ⟨286011526987,-143510813838,239591891452,252929691646⟩ :=
  advance bound12 check12

private theorem check14 : Cap.valid ⟨-147963708664,-162058224821,-139141197541,-90431139124⟩ (group 14 2) := by
  decide +kernel

theorem bound16 : Recorded 16 ⟨138047818323,-305569038659,100450693911,162498552522⟩ :=
  advance bound14 check14

end Submission.Lib.CliffordNegative
