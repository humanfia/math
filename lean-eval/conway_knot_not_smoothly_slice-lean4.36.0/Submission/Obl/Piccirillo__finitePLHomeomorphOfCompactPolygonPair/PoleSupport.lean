import ChallengeDeps
import Submission.Lib.GermLocalization

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

-- Adapted from same-tree o154/x0408, Subdivision.lean at 65e6aa0.
def SupportedIn (u : R3 ≃ₜ R3) (U : Set R3) : Prop :=
  ∃ K : Set R3, IsCompact K ∧ K ⊆ U ∧ EqOn u id Kᶜ

theorem SupportedIn.eq_off {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U)
    {x : R3} (hx : x ∉ U) : u x = x := by
  obtain ⟨K, _, hK, hfix⟩ := h
  exact hfix (fun h => hx (hK h))

theorem SupportedIn.eq_near {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U)
    {x : R3} (hx : x ∉ U) : ⇑u =ᶠ[𝓝 x] id := by
  obtain ⟨K, hc, hK, hfix⟩ := h
  exact Filter.mem_of_superset (hc.isClosed.isOpen_compl.mem_nhds (fun h => hx (hK h))) hfix

theorem SupportedIn.mapsTo {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U) :
    MapsTo u U U := by
  intro x hx
  by_contra hn
  exact hn ((u.injective (h.eq_off hn)).symm ▸ hx)

theorem SupportedIn.mono {u : R3 ≃ₜ R3} {U V : Set R3} (h : SupportedIn u U)
    (sub : U ⊆ V) : SupportedIn u V := by
  obtain ⟨K, hc, hK, hfix⟩ := h
  exact ⟨K, hc, hK.trans sub, hfix⟩

theorem SupportedIn.trans {u v : R3 ≃ₜ R3} {U : Set R3} (hu : SupportedIn u U)
    (hv : SupportedIn v U) : SupportedIn (u.trans v) U := by
  obtain ⟨K, hc, hK, hfix⟩ := hu
  obtain ⟨L, hd, hL, heq⟩ := hv
  refine ⟨K ∪ L, hc.union hd, union_subset hK hL, fun x hx => ?_⟩
  change v (u x) = x
  rw [hfix (fun hk => hx (Or.inl hk))]
  exact heq (fun hl => hx (Or.inr hl))


-- Adapted from same-tree o154/x0408, CircleLine.lean at a4f3b56.
def axialPoint (t : ℝ) : R3 := !₂[0,t,0]

theorem axial_mem {x : R3} : x ∈ range axialPoint ↔ x 0 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨h₀,h₂⟩
    refine ⟨x 1,?_⟩
    ext i
    fin_cases i
    · exact h₀.symm
    · rfl
    · exact h₂.symm

-- Adapted from same-tree o154/x0408, NormalizedTrace.lean at 8eb548a.
theorem axial_smul (t u : ℝ) : t • axialPoint u = axialPoint (t*u) := by
  ext i
  fin_cases i <;> simp [axialPoint,smul_eq_mul]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
