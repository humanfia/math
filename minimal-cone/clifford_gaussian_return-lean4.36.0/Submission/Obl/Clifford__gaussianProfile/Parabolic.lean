import Submission.Obl.Clifford__displacementSpatialBounds.Cylinder
import Submission.Obl.Clifford__displacementMixedBounds.Mixed
import Submission.Obl.Clifford__collocationCompactness.Upgrade

/-! # Parabolic estimates on a closed initial face

The coefficients may depend on a parameter, time, position, value and
spatial differential. Only a compact set of their arguments is relevant.
Time increases towards the interior of the domain. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {E T I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

abbrev Field (E : Type) := E × ℝ → ℝ
abbrev Input (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (T × ℝ) × E × OneJet E

structure Model (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  K : Set (Input E T)
  a : Input E T → Symb E
  g : Input E T → ℝ
  compact : IsCompact K
  sm : ∀ x ∈ K, ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ g x
  pos : ∀ x ∈ K, Ell (a x)

def box (E : Type) [NormedAddCommGroup E] (r : ℝ) : Set (E × ℝ) :=
  closedBall 0 r ×ˢ Icc 0 r

def state (t : T) (u : Field E) (p : E × ℝ) : Input E T :=
  ((t,p.2),p.1,oneJet (cut u p.2) p.1)

structure Solves (q : Model E T) (R : ℝ) (t : T) (u : Field E) : Prop where
  sm : ContDiff ℝ ∞ u
  mem : MapsTo (state t u) (box E R) q.K
  pde : ∀ p ∈ box E R,
    q.a (state t u p) (dd (cut u p.2) p.1) + dt u p = q.g (state t u p)

variable {R b d : ℝ} {q : Model E T} {t : I → T} {u : I → Field E}
    {K L : Set E} {n : ℕ}

theorem box_zero (E : Type) [NormedAddCommGroup E] (hR : 0 ≤ R) :
    (0 : E × ℝ) ∈ box E R :=
  ⟨mem_closedBall_self hR,le_rfl,hR⟩

def args (t : I → T) (u : I → Field E) (b : ℝ) (i : I × Icc (0:ℝ) b) (x : E) :=
  state (t i.1) (u i.1) (x,i.2.val)

theorem weighted (hR : 0 ≤ R) (hs : ∀ i, Solves q R (t i) (u i)) (hk : IsCompact K)
    (hn : 4 ≤ n) (hj : UJ K (n-1) (sections 0 b u)) :
    J K n (weight (sections 0 b u) n) (args t u b) := by
  have ht := UJ.param (I := I × Icc (0:ℝ) b) K n
    (q.compact.image (f := fun x => x.1.1) (by fun_prop)) (p := fun i => t i.1)
    (fun i => ⟨_,(hs i.1).mem (box_zero E hR),rfl⟩)
  have hv := UJ.param (I := I × Icc (0:ℝ) b) K n isCompact_Icc
    (p := fun i => i.2.val) (fun i => i.2.property)
  have hx := UJ.fixed (I × Icc (0:ℝ) b) n hk (p := id) (fun _ _ => contDiffAt_id)
  exact (Eqn.J_wt (ht.pair hv) _).pair ((Eqn.J_wt hx _).pair (Eqn.J_jet hn hj))

theorem boost [FiniteDimensional ℝ E] (hR : 0 < R)
    (hs : ∀ i, Solves q R (t i) (u i)) (hk : IsCompact K) (hK : K ⊆ ball 0 R)
    (hl : IsCompact L) (hlk : L ⊆ interior K) (hd : d < b) (hb : b ≤ R)
    (hn : 4 ≤ n+1) (hj : UJ K n (sections 0 b u)) :
    UJ L (n+1) (sections 0 d u) := by
  let A (i) := q.a ∘ args t u b i
  have hm (i) (x : E) (hx : x ∈ ball 0 R) : (x,(i : I × Icc (0:ℝ) b).2.val) ∈ box E R :=
    ⟨ball_subset_closedBall hx,i.2.property.1,i.2.property.2.trans hb⟩
  have hx (i) : MapsTo (args t u b i) K q.K :=
    fun x h => (hs i.1).mem (hm i x (hK h))
  have ha : IsCompact (q.a '' q.K) := q.compact.image_of_continuousOn
    (fun x h => (q.sm x h).1.continuousAt.continuousWithinAt)
  obtain ⟨c,hA⟩ := uniform_of_compact (A := A) ha
    (by rintro _ ⟨x,h,rfl⟩; exact q.pos x h) (fun i x h => mem_image_of_mem _ (hx i h))
  have hw := weighted hR.le hs hk hn hj
  refine gain hn hk hl hlk hd (fun i _ _ _ _ => Eventually.of_forall fun _ =>
    (hs i).sm.contDiffAt) hj hA ?_ ?_
  · exact Eqn.wt_comp hn hw (UJ.fixed _ _ q.compact (p := q.a) fun x h => (q.sm x h).1) hx
  apply (Eqn.wt_comp hn hw (UJ.fixed _ _ q.compact (p := q.g) fun x h => (q.sm x h).2) hx).congr
  intro i x h
  filter_upwards [isOpen_ball.mem_nhds (hK h)] with y hy
  exact (hs i.1).pde _ (hm i y hy)

end Submission.Obl.Clifford__gaussianProfile.Regularity
