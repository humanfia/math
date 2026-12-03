import Submission.Obl.br3_packet_preliminary_rate.FiniteTransfer

set_option linter.unusedSectionVars false

open MeasureTheory

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score

/-- The contributor comparison for arbitrary geometric cell alphabets. Only
their finite image on the retained observations is counted. -/
theorem exists_root_score_transfer {n m k : ℕ} {β : Type*} [DecidableEq β]
    (p : Fin m → Fin k → ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : ∑ o, ∑ d, p o d = 1)
    (ω : Fin m → ℝ) (hω : ∀ o, 0 ≤ ω o) (hpos : ∀ o d, 0 < p o d → 0 < ω o)
    (energy : Fin n → ℝ) (he : ∀ i, 0 ≤ energy i) (wt : Fin k → ℝ) (ℓ : ℝ)
    (s : Finset (Fin m)) (hs : ∀ o d, 0 < p o d → o ∈ s)
    (Z : Fin m → β) (cand : β → Finset (Fin n)) (κ : β → ℤ) (dk : Fin k → ℤ)
    (htime : ∀ o d, 0 < p o d → κ (Z o) = dk d)
    {B : ℝ} (hB : 0 < B)
    (hmass : ∀ o d, 0 < p o d →
      0 < ∑ i ∈ cand (Z o), energy i ∧
      (∑ o' ∈ s.filter (fun o' => Z o' = Z o), ω o') ≤ B * ∑ i ∈ cand (Z o), energy i)
    {NB L L' : ℕ} (hNBpos : 0 < NB) (hLpos : 0 < L)
    (hNB : (s.image (fun o => κ (Z o))).card ≤ NB)
    (hL : ∀ i c, ((s.image Z).filter (fun z => κ z = c ∧ i ∈ cand z)).card ≤ L)
    (tag : Fin n → Fin k → Fin L') :
    ∃ q : Fin n → (Fin k × Fin L') → ℝ,
      (∀ i j, 0 ≤ q i j) ∧ (∑ i, ∑ j, q i j = 1) ∧
      (∀ i j, 0 < q i j → 0 < energy i ∧
        ∃ o d, 0 < p o d ∧ i ∈ cand (Z o) ∧ j = (d, tag i d)) ∧
      frozenScore p ω wt ℓ ≤ frozenScore q energy (fun j => wt j.1) ℓ +
        Real.log NB + (3 / 2 : ℝ) * Real.log L +
        (1 / 2 : ℝ) * Real.log L' + (3 / 2 : ℝ) * Real.log B := by
  classical
  have htotal : 0 < ∑ o, ∑ d, p o d := by rw [hprob]; norm_num
  obtain ⟨o₀, -, ho₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun o (_ : o ∈ Finset.univ) => Finset.sum_nonneg fun d _ => hp o d)).mp htotal
  obtain ⟨d₀, -, hp₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun d (_ : d ∈ Finset.univ) => hp o₀ d)).mp ho₀
  let Cell := ↥(Finset.univ.image Z)
  let ζ : Fin m → Cell := fun o => ⟨Z o, Finset.mem_image_of_mem Z (Finset.mem_univ o)⟩
  letI : MeasurableSpace Cell := ⊤
  letI : MeasurableSingletonClass Cell := inferInstance
  letI : Nonempty Cell := ⟨ζ o₀⟩
  let Time := ↥(Finset.univ.image (fun o => κ (Z o)))
  let Ct : Cell → Time := fun z => ⟨κ z.val, by
    obtain ⟨o, ho, hz⟩ := Finset.mem_image.mp z.property
    exact Finset.mem_image.mpr ⟨o, ho, congrArg κ hz⟩⟩
  letI : Nonempty Time := ⟨Ct (ζ o₀)⟩
  let Dt : Fin k → Time := fun d =>
    if hd : dk d ∈ Finset.univ.image (fun o => κ (Z o)) then ⟨dk d, hd⟩ else Ct (ζ o₀)
  have htime' (o : Fin m) (d : Fin k) (hod : 0 < p o d) : Ct (ζ o) = Dt d := by
    have hd : dk d ∈ Finset.univ.image (fun o => κ (Z o)) := by
      rw [← htime o d hod]
      exact Finset.mem_image_of_mem (fun o => κ (Z o)) (Finset.mem_univ o)
    dsimp only [Dt]
    rw [dif_pos hd]
    apply Subtype.ext
    exact htime o d hod
  let mm : Fin m → ℝ := fun o => if o ∈ s then ω o else 0
  have hmm : ∀ o, 0 ≤ mm o := by intro o; dsimp [mm]; split_ifs; exact hω o; exact le_rfl
  have hmpos (o : Fin m) (d : Fin k) (hod : 0 < p o d) : 0 < mm o := by
    simpa only [mm, if_pos (hs o d hod)] using hpos o d hod
  have hcoarse (o : Fin m) : coarsenMass ζ mm (ζ o) =
      ∑ o' ∈ s.filter (fun o' => Z o' = Z o), ω o' := by
    simp only [coarsenMass, Finset.sum_filter]
    calc
      _ = ∑ o' ∈ s, if ζ o' = ζ o then mm o' else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro o' _ hnot
        simp [mm, hnot]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro o' ho'
        have hζeq : ζ o' = ζ o ↔ Z o' = Z o :=
          ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        by_cases hz : Z o' = Z o
        · have hh := hζeq.mpr hz
          simp only [if_pos hh, if_pos hz, mm, if_pos ho']
        · have hh : ζ o' ≠ ζ o := fun h => hz (hζeq.mp h)
          simp only [if_neg hh, if_neg hz]
  let cells : Finset Cell := s.image ζ
  let times : Finset Time := cells.image Ct
  have hNB' : times.card ≤ NB := by
    have hcard : times.card = (times.image Subtype.val).card :=
      (Finset.card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hcard]
    simpa only [times, cells, Finset.image_image, Function.comp_def, Ct, ζ] using hNB
  have hL' (i : Fin n) (c : Time) :
      (cells.filter (fun z => Ct z = c ∧ i ∈ cand z.val)).card ≤ L := by
    let F := cells.filter (fun z => Ct z = c ∧ i ∈ cand z.val)
    have hcard : F.card = (F.image Subtype.val).card :=
      (Finset.card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hcard]
    apply le_trans (Finset.card_le_card ?_) (hL i c.val)
    intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    have hh := Finset.mem_filter.mp hz'
    have hzβ : z'.val ∈ s.image Z := by
      obtain ⟨o, ho, hzo⟩ := Finset.mem_image.mp hh.1
      exact Finset.mem_image.mpr ⟨o, ho, congrArg Subtype.val hzo⟩
    exact Finset.mem_filter.mpr ⟨hzβ, congrArg Subtype.val hh.2.1, hh.2.2⟩
  obtain ⟨q, hq, hqsum, hqsupp, hbound⟩ := exists_root_score_transfer_finite p hp hprob
    mm hmm hmpos energy he wt ℓ ζ (fun z : Cell => cand z.val) Ct Dt htime' hB
    (fun o d hod => ⟨(hmass o d hod).1, by rw [hcoarse o]; exact (hmass o d hod).2⟩)
    cells times (fun o d hod => Finset.mem_image_of_mem ζ (hs o d hod))
    (fun z hz => Finset.mem_image_of_mem Ct hz) hNBpos hLpos hNB' hL' tag
  refine ⟨q, hq, hqsum, ?_, ?_⟩
  · simpa only [ζ] using hqsupp
  · have hlog : (∑ o, ∑ d, p o d * Real.log (ω o)) =
        ∑ o, ∑ d, p o d * Real.log (mm o) := by
      apply Finset.sum_congr rfl
      intro o _
      apply Finset.sum_congr rfl
      intro d _
      rcases (hp o d).eq_or_lt with hz | hod
      · simp [← hz]
      · simp [mm, hs o d hod]
    have hscore : frozenScore p ω wt ℓ = frozenScore p mm wt ℓ := by
      unfold frozenScore
      rw [hlog]
    rw [hscore]
    simpa only [Fintype.card_fin] using hbound

end Submission.Obl.br3_packet_preliminary_rate
