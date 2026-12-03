import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

noncomputable def planarCellCenter (h : ℝ) (k : ℤ × ℤ) : E2 :=
  !₂[((k.1 : ℝ) + 1 / 2) * h, ((k.2 : ℝ) + 1 / 2) * h]

theorem inRect_planarCellCenter {h : ℝ} (hh : 0 < h) (v : E2) :
    InRect LinearIsometry.id
      (planarCellCenter h (Submission.Obl.br3_packet_preliminary_rate.cellIdx h v)) h h v := by
  let k := Submission.Obl.br3_packet_preliminary_rate.cellIdx h v
  have hcenter : Submission.Obl.br3_packet_preliminary_rate.NearCell h 0 k
      (planarCellCenter h k) := by
    simp [Submission.Obl.br3_packet_preliminary_rate.NearCell, planarCellCenter, hh.ne']
  have hv := Submission.Obl.br3_packet_preliminary_rate.nearCell_cellIdx h v
  have hcoord (j : Fin 2) : |v j - planarCellCenter h k j| ≤ h := by
    have h := Submission.Obl.br3_packet_preliminary_rate.NearCell.coord_sub_le hh hv hcenter j
    simp only [add_zero] at h
    exact h.trans (by linarith)
  exact ⟨by simpa only [InRect, LinearIsometry.id_apply, PiLp.sub_apply] using hcoord 0,
    by simpa only [LinearIsometry.id_apply, PiLp.sub_apply] using hcoord 1⟩

abbrev IsotropicKey := ℤ × (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def isotropicKey (S : PacketSystem) (r : ℝ) (O : Fin S.m) : IsotropicKey :=
  ⟨S.box (S.c O), Submission.Obl.br3_packet_preliminary_rate.cellIdx (S.ε ^ r) (S.W O),
    Submission.Obl.br3_packet_preliminary_rate.cellIdx (S.ε ^ (r + S.t)) (S.refPos O)⟩

noncomputable def isotropicAperture (S : PacketSystem) (r : ℝ) (key : IsotropicKey) : Aperture :=
  ⟨key.1, LinearIsometry.id, planarCellCenter (S.ε ^ r) key.2.1,
    planarCellCenter (S.ε ^ (r + S.t)) key.2.2, r, r⟩

theorem isotropicAperture_compatible (S : PacketSystem) {r : ℝ} (he : 0 < S.ε)
    (O : Fin S.m) : S.Compat O (isotropicAperture S r (isotropicKey S r O)) :=
  ⟨rfl, inRect_planarCellCenter (Real.rpow_pos_of_pos he _) _,
    inRect_planarCellCenter (Real.rpow_pos_of_pos he _) _⟩

/-- Exactly the occupied physical grid keys, enumerated by a finite aperture
alphabet. Equal labels mean equal literal keys in both directions. -/
structure IsotropicMenu (S : PacketSystem) (r : ℝ) where
  count : ℕ
  key : Fin count → IsotropicKey
  index : Fin S.m → Fin count
  key_index : ∀ O, key (index O) = isotropicKey S r O
  key_injective : Function.Injective key

noncomputable def isotropicMenu (S : PacketSystem) (r : ℝ) : IsotropicMenu S r := by
  classical
  let keys := Finset.univ.image (isotropicKey S r)
  let KeyType := {key // key ∈ keys}
  let e : Fin (Fintype.card KeyType) ≃ KeyType := (Fintype.equivFin KeyType).symm
  refine ⟨Fintype.card KeyType, fun j => (e j).val,
    fun O => e.symm ⟨isotropicKey S r O, Finset.mem_image_of_mem _ (Finset.mem_univ O)⟩,
    ?_, ?_⟩
  · intro O
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro i j h
    exact e.injective (Subtype.ext h)

namespace IsotropicMenu

variable {S : PacketSystem} {r : ℝ} (M : IsotropicMenu S r)

noncomputable def apertures (j : Fin M.count) : Aperture := isotropicAperture S r (M.key j)

theorem compatible (he : 0 < S.ε) (O : Fin S.m) : S.Compat O (M.apertures (M.index O)) := by
  unfold apertures
  rw [M.key_index]
  exact isotropicAperture_compatible S he O

theorem index_eq_iff_key_eq (O O' : Fin S.m) :
    M.index O = M.index O' ↔ isotropicKey S r O = isotropicKey S r O' := by
  rw [← M.key_index O, ← M.key_index O']
  exact M.key_injective.eq_iff.symm

end IsotropicMenu

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] (p : ExtendedLaw S D Ω)

/-- Literal isotropic aperture replacement at any admissible depth. The
entire sample probability and its physical site map are kept. -/
noncomputable def replaceIsotropic {r : ℝ} (M : IsotropicMenu S r)
    (he : 0 < S.ε) (hr : 0 ≤ r) (hrmax : r ≤ (S.HP - S.t) / 2) :
    ExtendedLaw S M.apertures Ω where
  probability := p.probability
  site := p.site
  label ω := M.index (p.site ω)
  nonneg := p.nonneg
  total := p.total
  support ω hω := ⟨⟨hr, le_rfl, hrmax⟩, M.compatible he _, (p.support ω hω).2.2⟩

/-- The replacement score has exactly isotropic weight `2r`, computed on
the physical site and the actual occupied-grid aperture label. -/
theorem replaceIsotropic_score [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {r : ℝ} (M : IsotropicMenu S r) (he : 0 < S.ε) (hr : 0 ≤ r)
    (hrmax : r ≤ (S.HP - S.t) / 2) (γ : ℝ) :
    (p.replaceIsotropic M he hr hrmax).score γ =
      entropy (tableMeasure p.probability) p.site +
      (1 / 2 : ℝ) * conditional (tableMeasure p.probability) p.site (fun ω => M.index (p.site ω)) +
      (3 / 2 : ℝ) * (∑ ω, p.probability ω * Real.log (S.mass (p.site ω))) + S.ℓ * r := by
  rw [score_eq]
  simp only [replaceIsotropic]
  change _ + _ + _ + (S.ℓ / 2) *
    (∑ ω, p.probability ω * apWeight γ r r) = _
  have hweight : apWeight γ r r = 2 * r := by unfold apWeight; ring
  rw [hweight, ← Finset.sum_mul, p.total, one_mul]
  ring

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
