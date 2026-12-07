-- From this LOT tree, o064/x0166 at 150d5db, PresentationCharts.lean.
import Submission.Lib.FiniteBorelFiltration
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OrbitSlice

/-! Transport between arbitrary presentations of the finite Borel quotient. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.PresentationCharts

open Set Topology ProjectiveCell BorelCoordinates
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration

variable {b c N : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Standard (b c N : ℕ) := BorelLift.Space (Fin b → ℝ) (Fin c → ℂ) (Fin N → ℂ)

def standard (b c N : ℕ) : Presentation b c N (Standard b c N) where
  project := BorelLift.project _ _ _
  quotient := BorelLift.project_open
  fiber _ _ := BorelLift.project_eq

private def change (A : Presentation b c N Y) (B : Presentation b c N Z) : C(Y,Z) :=
  descend A.project A.quotient.isQuotientMap ⟨B.project,B.quotient.continuous⟩
    (fun u v huv => (B.fiber u v).mpr ((A.fiber u v).mp huv))

private theorem change_project (A : Presentation b c N Y) (B : Presentation b c N Z) (u) :
    change A B (A.project u) = B.project u := descend_eq ..

/-- The fiber relation alone determines the topology because each projection is quotient. -/
def presentationEquiv (A : Presentation b c N Y) (B : Presentation b c N Z) : Y ≃ₜ Z where
  toFun := change A B
  invFun := change B A
  left_inv y := by obtain ⟨u,rfl⟩ := A.quotient.surjective y; rw [change_project,change_project]
  right_inv z := by obtain ⟨u,rfl⟩ := B.quotient.surjective z; rw [change_project,change_project]
  continuous_toFun := (change A B).continuous
  continuous_invFun := (change B A).continuous

theorem equiv_project (A : Presentation b c N Y) (B : Presentation b c N Z) (u) :
    presentationEquiv A B (A.project u) = B.project u := change_project ..

theorem equiv_liftSet (A : Presentation b c N Y) (B : Presentation b c N Z) (K : Set (State b c)) :
    presentationEquiv A B ⁻¹' B.liftSet K = A.liftSet K := by
  ext y
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,(presentationEquiv A B).injective ((equiv_project A B u).trans he)⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,(equiv_project A B u).symm⟩

theorem mem_lift (B : Presentation b c N Y) {K : Set (State b c)}
    (hK : ∀ z : ℂ, ‖z‖ = 1 → ∀ y ∈ K, rotate z y ∈ K) (x : State b c) (w : Sphere N) :
    B.project (x,w) ∈ B.liftSet K ↔ x ∈ K := by
  refine ⟨?_,fun hx => ⟨(x,w),⟨hx,trivial⟩,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  obtain ⟨z,hz,hr,_⟩ := (B.fiber (x,w) u).mp he.symm
  rw [← show rotate z u.1 = x from hr]
  exact hK z hz u.1 hu.1

theorem orbit_stable (x : State b c) (z : ℂ) (hz : ‖z‖ = 1) (v : State b c) (hv : v ∈ orbit x) :
    rotate z v ∈ orbit x := by
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨z*w,by rw [norm_mul,hz,hw,one_mul],Prod.ext rfl (mul_smul z w x.2)⟩

theorem orbit_closed (x : State b c) : IsClosed (orbit x) := by
  let U := Metric.sphere (0:ℂ) 1
  have h : orbit x = (fun z : ℂ => rotate z x) '' U := by
    ext v
    simp [orbit,U]
  rw [h]
  have hc : Continuous (fun z : ℂ => rotate z x) := continuous_const.prodMk (continuous_id.smul continuous_const)
  exact ((isCompact_sphere _ _).image hc).isClosed

theorem lift_closed (B : Presentation b c N Y) {K : Set (State b c)} (hc : IsClosed K)
    (hK : ∀ z : ℂ, ‖z‖ = 1 → ∀ y ∈ K, rotate z y ∈ K) : IsClosed (B.liftSet K) := by
  apply B.quotient.isQuotientMap.isClosed_preimage.mp
  have he : B.project ⁻¹' B.liftSet K = Prod.fst ⁻¹' K := by ext u; exact mem_lift B hK u.1 u.2
  rw [he]
  exact hc.preimage continuous_fst

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.PresentationCharts
