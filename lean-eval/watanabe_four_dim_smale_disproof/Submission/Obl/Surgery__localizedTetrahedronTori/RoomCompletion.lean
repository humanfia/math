import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchedMotions

/-! A global smooth completion of all stationary cuts near each moving
room. At each stationary site a single ambient deletion protects both its
shared static leaf and the leaf pointing at that moving room. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section
variable (S : PhysicalSurgerySystem.System)

theorem enlarged_bounded {i : Fin 4} {c : LeafColor} {x : E} (hx : x ∈ (placed S i).enlarged c) : ‖x‖ < 1/2 := by
  rw [enlarged_eq] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  exact S.disk.bounded i v ⟨hv.1,hv.2.1,fun _ h ↦ by contradiction⟩

private theorem protect_both (c d : LeafColor) : ∃ w : ℝ × ℝ, c.protects w.1 w.2 ∧ d.protects w.1 w.2 := by
  cases c <;> cases d <;> first
    | (refine ⟨(1,0),?_⟩; solve | simp [LeafColor.protects])
    | (refine ⟨(0,1),?_⟩; solve | simp [LeafColor.protects])
    | (refine ⟨(1,1),?_⟩; solve | simp [LeafColor.protects])

def adjusted (i : Fin 4) (c : LeafColor) (w : ℝ × ℝ) :=
  (staticAmbient S i (w.1,w.2,0)).symm.trans (completion S i c).symm

theorem adjusted_eq {i : Fin 4} (hi : i.val ≤ 1) (c d : LeafColor)
    (w : ℝ × ℝ) (hd : d.protects w.1 w.2) {x : E} (hx : x ∉ (placed S i).enlarged d) :
    adjusted S i c w x = residual S i c x := by
  have e := (placed S i).keeps d w hd (true,0) x (Or.inr hx)
  rw [active_motion S hi] at e
  have e' := (staticAmbient S i (w.1,w.2,0)).symm_apply_eq.mpr e.symm
  change (completion S i c).symm ((staticAmbient S i (w.1,w.2,0)).symm x) = residual S i c x
  apply (completion S i c).symm_apply_eq.mpr
  exact e'.trans (read_residual S i hi c x)

/-- One supported global diffeomorphism for a fixed target room. -/
structure SiteCompletion (A : ResidualCharts.Cut E) (K : Set E) where
  diffeo : E ≃ₘ[ℝ] E
  fixed : EqOn diffeo id A.roomᶜ
  agree : ∀ x ∈ K, diffeo =ᶠ[𝓝 x] A.perm

namespace SiteCompletion
variable {A B : ResidualCharts.Cut E} {K : Set E} (U : SiteCompletion A K) (V : SiteCompletion B K)

def toggle (b : Bool) : SiteCompletion (A.toggle b) K := by
  cases b
  · exact ⟨Diffeomorph.refl _ _ _,fun _ _ ↦ rfl,fun _ _ ↦ EventuallyEq.rfl⟩
  · exact U

def join (dis : Disjoint A.room B.room) : SiteCompletion (A.join B dis) K where
  diffeo := V.diffeo.trans U.diffeo
  fixed := by
    intro x h
    change U.diffeo (V.diffeo x) = x
    rw [V.fixed (fun k ↦ h (Or.inr k)),id_eq,U.fixed (fun k ↦ h (Or.inl k)),id_eq]
  agree x hx := by
    filter_upwards [U.agree x hx,V.agree x hx] with y ha hb
    change U.diffeo (V.diffeo y) = A.perm (B.perm y)
    rw [hb]
    by_cases hy : y ∈ B.room
    · have ho := disjoint_right.mp dis (B.preserves hy)
      rw [U.fixed ho,A.fixed ho]
    · rw [B.fixed hy,id_eq,ha]

end SiteCompletion

theorem complete_neighbor (i j : Fin 4) (hi : i.val ≤ 1) (hij : i ≠ j) (c : LeafColor) :
    Nonempty (SiteCompletion (cut S i hi c) (S.disk.room j)) := by
  obtain ⟨d,hd⟩ := neighbor_exists i j hij
  obtain ⟨w,hc,hw⟩ := protect_both c d
  refine ⟨⟨adjusted S i c w,?_,?_⟩⟩
  · intro x hx
    exact (adjusted_eq S hi c c w hc hx).trans (residual_fixed S i c hx)
  · intro x hx
    have hn : x ∈ neighbor S i d := by simpa only [neighbor,hd] using hx
    have ho := disjoint_left.mp (neighbor_disjoint S i d) hn
    filter_upwards [(compact_enlarged S i d).isClosed.isOpen_compl.mem_nhds ho] with y hy
    exact adjusted_eq S hi c d w hw hy

theorem completed_room (a b : Bool) (j : Fin 4) (hj : 1 < j.val) :
    Nonempty (SiteCompletion (change S a b) (S.disk.room j)) := by
  have h₀ : (0 : Fin 4) ≠ j := by intro h; subst j; contradiction
  have h₁ : (1 : Fin 4) ≠ j := by intro h; subst j; exact (lt_irrefl _ hj)
  obtain ⟨U⟩ := complete_neighbor S 0 j (by decide) h₀ .peg
  obtain ⟨V⟩ := complete_neighbor S 1 j (by decide) h₁ .mark
  exact ⟨(U.toggle a).join (V.toggle b) (first_second S a b)⟩

theorem change_bounded (a b : Bool) {x : E} (hx : x ∈ (change S a b).room) : ‖x‖ < 1/2 := by
  rcases hx with h | h
  · rw [first,ResidualCharts.Cut.toggle_room] at h
    exact enlarged_bounded S (i := 0) (c := .peg) h
  · rw [second,ResidualCharts.Cut.toggle_room] at h
    exact enlarged_bounded S (i := 1) (c := .mark) h

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
