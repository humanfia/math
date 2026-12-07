-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/BandPlacement/Ambient.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandPlacement/Ambient.lean.
-- Adapted from o030/x0078, branch x0056 at 73d5bfa, Submission/Lib/SpatialBandWindows/Ambient.lean.
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Lib.KnotTrace

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
open Submission.Lib
open Set Function Filter Metric LeanEval.KnotTheory
open scoped ContDiff Topology Manifold

theorem regular_of_left_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (left : LeftInverse g f) (x : E) :
    Injective (fderiv ℝ f x) := by
  have eq : g ∘ f = id := funext left
  have h := fderiv_comp x (sg.differentiable (by decide) _) (sf.differentiable (by decide) _)
  rw [eq,fderiv_id] at h
  exact Injective.of_comp (f := fderiv ℝ g (f x)) (show Injective ((fderiv ℝ g (f x)).comp (fderiv ℝ f x))
    from h ▸ injective_id)

private theorem extend_changes {K O : Set R3} (ck : IsCompact K) (op : IsOpen O) (sub : K ⊆ O)
    (u : ℝ × R3 → R3) (su : ContDiff ℝ ∞ u) (start : ∀ x ∈ K, u (0,x) = x) :
    ∃ m : ℝ × R3 → R3, ContDiff ℝ ∞ m ∧ (∀ x, m (0,x) = x) ∧
      (∀ t x, x ∉ O → m (t,x) = x) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ x ∈ K, m (t,x) = u (t,x)) ∧
        ∃ e : R3 ≃ₘ[ℝ] R3, ∀ x, e x = m (t,x) := by
  obtain ⟨Z,cZ,kZ,zo⟩ := exists_compact_between ck op sub
  obtain ⟨φ,sφ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior ck.isClosed kZ
  let m (p : ℝ × R3) := p.2 + φ p.2 • (u p - u (0,p.2))
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add ((sφ.comp contDiff_snd).smul
    (su.sub (su.comp (contDiff_const.prodMk contDiff_snd))))
  have fix (t : ℝ) (x : R3) (hx : x ∉ Z) : m (t,x) = x := by
    have zero : φ x = 0 := notMem_support.mp (supp ▸ (fun h => hx (interior_subset h)))
    simp [m,zero]
  have m0 (x : R3) : m (0,x) = x := by simp [m]
  refine ⟨m,sm,m0,fun t x hx => fix t x (fun h => hx (zo h)),?_⟩
  filter_upwards [MarkedSuperlevels.eventually_diffeomorph sm m0 cZ fix] with t ht
  exact ⟨fun x hx => by simp only [m,(one x).mp hx,one_smul,start x hx]; abel,ht⟩

private theorem spacetime_regular {m : ℝ × R3 → R3} (sm : ContDiff ℝ ∞ m) {t : ℝ} {x : R3}
    (reg : Injective (fderiv ℝ (fun y => m (t,y)) x)) :
    Injective (fderiv ℝ (fun p : ℝ × R3 => (p.1,m p)) (t,x)) := by
  let A := fderiv ℝ m (t,x)
  have d := (sm.differentiable (by decide) (t,x)).hasFDerivAt
  have slice : fderiv ℝ (fun y => m (t,y)) x = A.comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
    (d.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [(hasFDerivAt_fst.prodMk d).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ e
  have h₁ : a = 0 := congrArg Prod.fst e
  subst a
  have h₂ : A (0,v) = 0 := congrArg Prod.snd e
  have eq : fderiv ℝ (fun y => m (t,y)) x v = fderiv ℝ (fun y => m (t,y)) x 0 := by
    rw [map_zero,slice]; exact h₂
  exact Prod.ext rfl (reg eq)

/-- Joint smoothness of the inverses follows from regularity of each spatial
slice by applying the inverse function theorem to the spacetime map. -/
theorem ambientIsotopy_of_slices (m : ℝ × R3 → R3) (sm : ContDiff ℝ ∞ m)
    (start : ∀ x, m (0,x) = x)
    (slices : ∀ t : ℝ, ∃ e : Diffeomorph 𝓘(ℝ,R3) 𝓘(ℝ,R3) R3 R3 ∞, ∀ x, e x = m (t,x)) :
    ∃ H : AmbientIsotopy, ∀ t x, H.H t x = m (t,x) := by
  choose e he using slices
  let F (p : ℝ × R3) := (p.1,m p)
  let G (p : ℝ × R3) := (p.1,(e p.1).symm p.2)
  have gf : LeftInverse G F := fun ⟨t,x⟩ => Prod.ext rfl (by
    change (e t).symm (m (t,x)) = x
    rw [← he,(e t).symm_apply_apply])
  have fg : RightInverse G F := fun ⟨t,x⟩ => Prod.ext rfl (by
    change m (t,(e t).symm x) = x
    rw [← he,(e t).apply_symm_apply])
  have sf : ContDiff ℝ ∞ F := contDiff_fst.prodMk sm
  have reg (p : ℝ × R3) : Injective (fderiv ℝ F p) := by
    apply spacetime_regular sm
    have eq : (fun y => m (p.1,y)) = e p.1 := funext fun y => (he _ _).symm
    rw [eq]
    exact regular_of_left_inverse (e p.1).contMDiff.contDiff
      (e p.1).symm.contMDiff.contDiff (e p.1).symm_apply_apply _
  have smoothInv : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := G y
    let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x) (LinearMap.ker_eq_bot.mpr (reg x))
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (reg x)))
    have der : HasFDerivAt F (D : (ℝ × R3) →L[ℝ] (ℝ × R3)) x := (sf.differentiable (by decide) x).hasFDerivAt
    let ch := sf.contDiffAt.toOpenPartialHomeomorph F der (by decide)
    have xc : x ∈ ch.source := sf.contDiffAt.mem_toOpenPartialHomeomorph_source der (by decide)
    have yc : F x ∈ ch.target := ch.map_source xc
    have equal : G =ᶠ[𝓝 (F x)] ch.symm := by
      filter_upwards [ch.open_target.mem_nhds yc] with z hz
      exact gf.injective ((fg z).trans (ch.right_inv hz).symm)
    have sc : ContDiffAt ℝ ∞ ch.symm (F x) := sf.contDiffAt.to_localInverse der (by decide)
    exact fg y ▸ sc.congr_of_eventuallyEq equal
  refine ⟨⟨fun t x => m (t,x),fun t x => (e t).symm x,sm,smoothInv.snd,
    fun t x => congrArg Prod.snd (gf (t,x)),fun t x => congrArg Prod.snd (fg (t,x)),
    funext start⟩, fun _ _ => rfl⟩

/-- A smooth ambient isotopy supported in O carries every marked point of K
from its first parametrization to its second. -/
def AmbientCarries {P : Type*} (O : Set R3) (K : Set P) (f g : P → R3) : Prop :=
  ∃ H : AmbientIsotopy, (∀ t : ℝ, EqOn (H.H t) id Oᶜ) ∧ ∀ x ∈ K, H.H 1 (f x) = g x

theorem AmbientCarries.trans {P : Type*} {O : Set R3} {K : Set P} {f g h : P → R3}
    (fg : AmbientCarries O K f g) (gh : AmbientCarries O K g h) : AmbientCarries O K f h := by
  obtain ⟨A,fa,ha⟩ := fg
  obtain ⟨B,fb,hb⟩ := gh
  let H : AmbientIsotopy := {
    H t x := B.H t (A.H t x)
    Hinv t x := A.Hinv t (B.Hinv t x)
    smooth := B.smooth.comp (contDiff_fst.prodMk A.smooth)
    smooth_inv := A.smooth_inv.comp (contDiff_fst.prodMk B.smooth_inv)
    inv_left := by intros; simp [A.inv_left,B.inv_left]
    inv_right := by intros; simp [A.inv_right,B.inv_right]
    start := by ext1 x; simp [A.start,B.start] }
  exact ⟨H,fun t x hx => (congrArg (B.H t) (fa t hx)).trans (fb t hx),
    fun x hx => (congrArg (B.H 1) (ha x hx)).trans (hb x hx)⟩

theorem AmbientCarries.symm {P : Type*} {O : Set R3} {K : Set P} {f g : P → R3}
    (fg : AmbientCarries O K f g) : AmbientCarries O K g f := by
  obtain ⟨A,fix,matchA⟩ := fg
  let H : AmbientIsotopy := {
    H := A.Hinv
    Hinv := A.H
    smooth := A.smooth_inv
    smooth_inv := A.smooth
    inv_left := A.inv_right
    inv_right := A.inv_left
    start := funext fun x => by simpa [A.start] using A.inv_left 0 x }
  exact ⟨H,fun t x hx => by simpa only [fix t hx,id_eq] using A.inv_left t x,
    fun x hx => by rw [← matchA x hx]; exact A.inv_left _ _⟩

/-- A smooth family of parametrized embeddings on a fixed compact set
extends between any two times to a global smooth ambient isotopy. Its support
may be prescribed around the track. The mark set may have corners. -/
theorem smooth_ambient_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (ck : IsCompact K) {O : Set R3} (oO : IsOpen O)
    (F : ℝ × E → R3) (sF : ContDiff ℝ ∞ F) {J : Set ℝ} (conn : IsPreconnected J)
    (inside : ∀ t ∈ J, MapsTo (fun x => F (t,x)) K O)
    (inj : ∀ t ∈ J, InjOn (fun x => F (t,x)) K)
    (imm : ∀ t ∈ J, ∀ x ∈ K, Injective (fderiv ℝ (fun y => F (t,y)) x))
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    AmbientCarries O K (fun x => F (a,x)) (fun x => F (b,x)) := by
  apply conn.induction₂ (fun t s => AmbientCarries O K (fun x => F (t,x)) (fun x => F (s,x)))
    _ (fun _ _ _ _ _ _ => AmbientCarries.trans) (fun _ _ _ _ => AmbientCarries.symm) ha hb
  intro t ht
  let f (x : E) := F (t,x)
  have sf : ContDiff ℝ ∞ f := sF.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨L,sL,invert⟩ := Lib.MarkedSuperlevels.compact_left_inverse sf ck (inj t ht) (imm t ht)
  let u (p : ℝ × R3) := F (t+p.1,L p.2)
  have su : ContDiff ℝ ∞ u := sF.comp ((contDiff_const.add contDiff_fst).prodMk (sL.comp contDiff_snd))
  obtain ⟨m,sm,m0,fixed,near⟩ := extend_changes (ck.image sf.continuous) oO
    (image_subset_iff.mpr (inside t ht)) u su (by
      rintro _ ⟨x,hx,rfl⟩
      simp only [u,add_zero,invert hx]; rfl)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds t hr)] with s hs
  let clock (v : ℝ) := (s-t) * Real.smoothTransition v
  have stay (v : ℝ) : clock v ∈ ball 0 r := by
    have le := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one v) (abs_nonneg (s-t))
    change dist ((s-t)*Real.smoothTransition v) 0 < r
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (le.trans_eq (mul_one _)).trans_lt (by simpa only [mem_ball,Real.dist_eq] using hs)
  let H (p : ℝ × R3) := m (clock p.1,p.2)
  have sH : ContDiff ℝ ∞ H := sm.comp ((((contDiff_const.mul Real.smoothTransition.contDiff).comp contDiff_fst)).prodMk contDiff_snd)
  obtain ⟨A,hA⟩ := ambientIsotopy_of_slices H sH (by simp [H,clock,m0])
    (fun v => (small (stay v)).2)
  refine ⟨A,fun v x hx => (hA _ _).trans (fixed _ _ hx),fun x hx => ?_⟩
  rw [hA]
  have matchX := (small (stay 1)).1 _ (mem_image_of_mem f hx)
  simpa [H,clock,u,invert hx] using matchX

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
