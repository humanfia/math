import Submission.Obl.Surgery__localizedTetrahedronTori.SixEdgeForms
import Submission.Obl.Surgery__localizedTetrahedronTori.GlobalPages
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Infinity

/-! A single four-disk contains the complete pages and their fillings.
The physical edge primitives are valid after the common disk rescaling
and in the inverse coordinates of each pair of placed pages. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.DiskPages

open Submission.Lib TetrahedronIntegral DiskAngular DrilledPages LinkedSpines
open SixSpatialEdges SixEdgeForms EdgeReadout RoundLink Set
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff Manifold

noncomputable section

variable (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ)

structure Placement where
  n : ℕ
  d : ℝ
  positive : 0 < d
  extended : ∀ e : Fin 6, ∀ t : ℝ, ∀ x ∈ enlarged (true,e) R r, ∀ y ∈ enlarged (false,e) R r,
    chord e n (t,x,y) ≠ 0
  separate : ∀ i j, i ≠ j → ∀ f g, compatible i j f g →
    Disjoint (GlobalPages.scaled d positive i n '' piece i (R i) (r i) f)
      (GlobalPages.scaled d positive j n '' piece j (R j) (r j) g)
  bounded : ∀ i x, x ∈ piece i (R i) (r i) (fun _ ↦ true) →
    ‖GlobalPages.scaled d positive i n x‖ < 1/2

/-- Additional compact tracks may be put in the same collared disk, whether
or not the tracks are contained in the height interval of the pages. -/
theorem exists_with (hr : ∀ i j, 0 < r i j) (K : Fin 4 → Set E) (hK : ∀ i, IsCompact (K i)) :
    ∃ P : Placement R r, ∀ i x, x ∈ K i → ‖GlobalPages.scaled P.d P.positive i P.n x‖ < 1/2 := by
  obtain ⟨n,hn,hsep⟩ := ((six_enlarged R r hr).and (all_fillings R r hr)).exists
  obtain ⟨d,hd,hs⟩ := GlobalPages.common_scale n
    (fun i ↦ piece i (R i) (r i) (fun _ ↦ true) ∪ K i)
    (fun i ↦ (compact_piece ..).union (hK i))
  exact ⟨⟨n,d,hd,hn,fun i j hij f g h ↦ GlobalPages.scaled_disjoint (hsep i j hij f g h) hd,
    fun i x hx ↦ hs i x (Or.inl hx)⟩,fun i x hx ↦ hs i x (Or.inr hx)⟩

namespace Placement

variable {R r} (P : Placement R r)

theorem regular : nonzero R r P.n := fun e t x hx y hy ↦
  P.extended e t x (body_subset_enlarged _ _ _ hx) y (body_subset_enlarged _ _ _ hy)

abbrev chart (i : Fin 4) := GlobalPages.scaled P.d P.positive i P.n

def room (i : Fin 4) := P.chart i '' body i R r

theorem compact_room (i : Fin 4) : IsCompact (P.room i) :=
  (compact_piece ..).image (P.chart i).continuous

theorem room_bounded {i : Fin 4} {y : E} (hy : y ∈ P.room i) : ‖y‖ < 1/2 := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact P.bounded i x ⟨hx.1,hx.2.1,fun _ h ↦ by contradiction⟩

theorem rooms_disjoint (i j : Fin 4) (h : i ≠ j) : Disjoint (P.room i) (P.room j) :=
  P.separate _ _ h _ _ (fun _ _ _ ↦ ⟨rfl,rfl⟩)

theorem distinct (e : Fin 6) {x y : E} (hx : x ∈ body (owner (true,e)) R r)
    (hy : y ∈ body (owner (false,e)) R r) :
    P.chart (owner (false,e)) y ≠ P.chart (owner (true,e)) x := by
  have he := P.regular e 0 x hx y hy
  rw [chord_start] at he
  intro h
  simp only [chart,GlobalPages.scaled_apply,smul_right_inj P.positive.ne'] at h
  exact sub_ne_zero.mp he h

def decode (e : Fin 6) (p : E × E) : E × E :=
  ((P.chart (owner (true,e))).symm p.1,(P.chart (owner (false,e))).symm p.2)

theorem smooth_decode (e : Fin 6) : ContDiff ℝ ∞ (P.decode e) :=
  ((P.chart _).symm.contDiff.comp contDiff_fst).prodMk ((P.chart _).symm.contDiff.comp contDiff_snd)

def model (e : Fin 6) := leaves e ∘ P.decode e
def primitive (e : Fin 6) := Prism.pull (P.decode e) (potential e P.n)

def chordMap (p : E × E) : E := p.2-p.1

theorem decode_room {l : Leaf} {p : E} (h : p ∈ P.room (owner l)) :
    (P.chart (owner l)).symm p ∈ body (owner l) R r := by
  obtain ⟨v,hv,rfl⟩ := h
  simpa only [Diffeomorph.symm_apply_apply]

def valid (e : Fin 6) := P.decode e ⁻¹' SixEdgeForms.domain e P.n

theorem isOpen_valid (e : Fin 6) : IsOpen (P.valid e) :=
  (SixEdgeForms.isOpen_domain e P.n).preimage (P.smooth_decode e).continuous

theorem enlarged_valid (hr : ∀ i j, 0 < r i j) (e : Fin 6) {p : E × E}
    (hx : (P.decode e p).1 ∈ enlarged (true,e) R r)
    (hy : (P.decode e p).2 ∈ enlarged (false,e) R r) : p ∈ P.valid e :=
  ⟨⟨enlarged_clear hr hx,enlarged_clear hr hy⟩,fun t _ ↦ P.extended e t _ hx _ hy⟩

theorem room_valid (hr : ∀ i j, 0 < r i j) (e : Fin 6) {p : E × E}
    (hx : p.1 ∈ P.room (owner (true,e))) (hy : p.2 ∈ P.room (owner (false,e))) : p ∈ P.valid e :=
  P.enlarged_valid hr e (body_subset_enlarged _ _ _ (P.decode_room hx))
    (body_subset_enlarged _ _ _ (P.decode_room hy))

theorem identity_on_valid (e : Fin 6) {p : E × E} (hv : p ∈ P.valid e) :
    ContDiffAt ℝ ∞ (P.primitive e) p ∧ extDeriv (P.primitive e) p =
      pull (P.model e) linkProductForm p - pull chordMap normalizedAngular p := by
  have hp := potential_at e P.n hv
  have h := moving_at e P.n ((P.smooth_decode e).contDiffAt (x := p)) hv
  refine ⟨Prism.smooth_pull (P.smooth_decode e).contDiffAt hp.1,?_⟩
  have hd := (smooth_difference e P.n).comp (P.smooth_decode e)
  have hn := hv.2 0 (by simp)
  rw [chord_start] at hn
  have sc := Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.normalizedAngular_pull_pos_smul
    (r := fun _ : E × E ↦ P.d) (d := difference e P.n ∘ P.decode e)
    (differentiableAt_const P.d) (hd.differentiable (by simp) p) P.positive hn
  have he : (fun y ↦ P.d • (difference e P.n ∘ P.decode e) y) = chordMap := by
    ext1 y
    rw [Function.comp_apply,difference,smul_sub]
    change P.chart _ ((P.chart _).symm y.2) - P.chart _ ((P.chart _).symm y.1) = y.2-y.1
    rw [Diffeomorph.apply_symm_apply,Diffeomorph.apply_symm_apply]
  rw [he] at sc
  exact h.trans (congrArg (_ - ·) sc.symm)

theorem primitive_identity (hr : ∀ i j, 0 < r i j) (e : Fin 6) {p : E × E}
    (hx : p.1 ∈ P.room (owner (true,e))) (hy : p.2 ∈ P.room (owner (false,e))) :
    ContDiffAt ℝ ∞ (P.primitive e) p ∧ extDeriv (P.primitive e) p =
      pull (P.model e) linkProductForm p - pull chordMap normalizedAngular p :=
  P.identity_on_valid e (P.room_valid hr e hx hy)

end Placement
end
end Submission.Obl.Surgery__localizedTetrahedronTori.DiskPages
