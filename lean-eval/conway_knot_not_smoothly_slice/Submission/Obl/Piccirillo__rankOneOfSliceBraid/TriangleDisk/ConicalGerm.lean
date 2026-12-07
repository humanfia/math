-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/ConicalGerm.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Germs
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ)

open Set Filter Topology Metric Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane ModelPlane Formulas AffineCharts)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

private theorem open_map_plane {f : Plane → Plane} (hf : Continuous f) (hi : Injective f) :
    IsOpenMap f := by
  let a := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane) (F := Plane)
    (by simp [ModelPlane,Plane,Module.finrank_prod])).toHomeomorph
  intro U hU
  let W := a ⁻¹' U
  let g (u : W) := a.symm (f (a u))
  have hg := Piccirillo__collarTriangulatedRegion.open_range_disk (hU.preimage a.continuous) g
    (a.symm.continuous.comp (hf.comp (a.continuous.comp continuous_subtype_val)))
    (a.symm.injective.comp (hi.comp (a.injective.comp Subtype.val_injective)))
  have eq : a '' range g = f '' U := by
    ext y
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨a u,u.2,(a.apply_symm_apply _).symm⟩
    · rintro ⟨u,hu,rfl⟩
      let v : W := ⟨a.symm u,by change a (a.symm u) ∈ U; simpa using hu⟩
      exact ⟨g v,mem_range_self v,by simp [g,v]⟩
  exact eq ▸ a.isOpenMap _ hg

private theorem inverse_linear_formulas {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (e : X ≃ₜ X) (F : Finset (X →ₗ[ℝ] X))
    (sel : ∀ x, ∃ L ∈ F, e x = L x) : Formulas e.symm := by
  classical
  let Z (i : F) : Set X := {y | i.val (e.symm y) = y}
  have hc (i : F) : IsClosed (Z i) :=
    isClosed_eq (i.val.continuous_of_finiteDimensional.comp e.symm.continuous) continuous_id
  have cover : (⋃ i, Z i) = univ := eq_univ_of_forall fun y => by
    obtain ⟨L,hL,hy⟩ := sel (e.symm y)
    exact mem_iUnion.mpr ⟨⟨L,hL⟩,hy.symm.trans (e.apply_symm_apply _)⟩
  let J := {i : F // (interior (Z i)).Nonempty}
  have bij (j : J) : Bijective j.val.val := by
    have hs : Z j.val ⊆ (LinearMap.range j.val.val : Set X) :=
      fun y hy => ⟨e.symm y,hy⟩
    have surj : Surjective j.val.val := LinearMap.range_eq_top.mp
      ((LinearMap.range j.val.val).eq_top_of_nonempty_interior' (j.2.mono (interior_mono hs)))
    exact ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
  let B (j : J) := (LinearEquiv.ofBijective j.val.val (bij j)).symm.toLinearMap.toAffineMap
  let := Fintype.ofFinite J
  refine ⟨Finset.univ.image B,fun y => ?_⟩
  have cZ : IsClosed (⋃ j : J, Z j.val) := isClosed_iUnion_of_finite fun j => hc _
  have sub : (⋃ i, interior (Z i)) ⊆ ⋃ j : J, Z j.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i,x,hi⟩,interior_subset hi⟩
  have all := (dense_iUnion_interior_of_closed hc cover).mono sub
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cZ.closure_eq ▸ all y)
  refine ⟨B j,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  exact (LinearEquiv.ofBijective j.val.val (bij j)).eq_symm_apply.mpr hj

private theorem ray_constant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} (hc : Continuous f) {F : Finset (X →ₗ[ℝ] X)} {r : ℝ}
    (sel : ∀ x ∈ ball 0 r, ∃ L ∈ F, f x = L x) (x : X)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxs : s • x ∈ ball 0 r) (hxt : t • x ∈ ball 0 r) :
    s⁻¹ • f (s • x) = t⁻¹ • f (t • x) := by
  let J := Ioi (0:ℝ) ∩ (fun q : ℝ => q • x) ⁻¹' ball 0 r
  have hconv : Convex ℝ J := (convex_Ioi _).inter
    ((convex_ball (0:X) r).linear_preimage ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x))
  let v (q : ℝ) := q⁻¹ • f (q • x)
  have hv : ContinuousOn v J :=
    ((continuousOn_id (s := J)).inv₀ fun q hq => ne_of_gt (show 0 < q from hq.1)).smul
      ((hc.comp (continuous_id.smul continuous_const)).continuousOn)
  have sub : v '' J ⊆ (fun L : X →ₗ[ℝ] X => L x) '' (F : Set (X →ₗ[ℝ] X)) := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨L,hL,he⟩ := sel _ hq.2
    exact ⟨L,hL,by simp [v,he,map_smul,smul_smul, (show 0 < q from hq.1).ne']⟩
  have hd := ((F.finite_toSet.image _).subset sub).isDiscrete
  exact ((hconv.isPreconnected.image _ hv).isDiscrete_iff_subsingleton.mp hd)
    (mem_image_of_mem _ ⟨hs,hxs⟩) (mem_image_of_mem _ ⟨ht,hxt⟩)

/-- An injective planar PL germ fixing the origin extends by its linear
pieces to a global positively homogeneous PL homeomorphism. -/
theorem homogeneous_plane_model {f : Plane → Plane} (hf : Continuous f) (h0 : f 0 = 0)
    (fg : Germ f 0) (inj : ∃ U ∈ 𝓝 (0:Plane), InjOn f U) :
    ∃ e : Plane ≃ₜ Plane, AffineCharts e ∧ ⇑e =ᶠ[𝓝 0] f := by
  classical
  obtain ⟨A,hA⟩ := fg
  obtain ⟨U,hU,hi⟩ := inj
  have discard (L : A) : ∀ᶠ x in 𝓝 (0:Plane), f x = L.val x → L.val 0 = 0 := by
    by_cases h : L.val 0 = 0
    · exact .of_forall fun _ _ => h
    · have hz : f 0 ≠ L.val 0 := by rw [h0]; exact Ne.symm h
      filter_upwards [(isOpen_ne_fun hf L.val.continuous_of_finiteDimensional).mem_nhds hz] with y hy
      exact fun e => (hy e).elim
  have hall := (Filter.eventually_all.mpr discard).and (hA.and hU)
  obtain ⟨r,hr,hrsel⟩ := Metric.mem_nhds_iff.mp hall
  let F := A.image AffineMap.linear
  have linear_sel (x : Plane) (hx : x ∈ ball 0 r) : ∃ L ∈ F, f x = L x := by
    obtain ⟨h,⟨a,ha,eq⟩,_⟩ := hrsel hx
    refine ⟨a.linear,Finset.mem_image_of_mem _ ha,eq.trans ?_⟩
    simpa [h ⟨a,ha⟩ eq] using congrFun a.decomp x
  have injB : InjOn f (ball 0 r) := hi.mono fun _ hx => (hrsel hx).2.2
  let k (x : Plane) := r/(‖x‖+1)
  have hk (x) : 0 < k x := div_pos hr (by positivity)
  have ck : Continuous k := continuous_const.div (continuous_norm.add continuous_const)
    (fun x => ne_of_gt (by positivity : (0:ℝ) < ‖x‖ + 1))
  have inside (x) : k x • x ∈ ball 0 r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (hk _)]
    dsimp only [k]
    rw [div_mul_eq_mul_div,(div_lt_iff₀ (by positivity : 0 < ‖x‖+1))]
    linarith
  let m (x : Plane) := (k x)⁻¹ • f (k x • x)
  have cm : Continuous m :=
    (ck.inv₀ fun x => (hk x).ne').smul (hf.comp (ck.smul continuous_id))
  have formula (x : Plane) (s : ℝ) (hs : 0 < s) (hxs : s • x ∈ ball 0 r) :
      m x = s⁻¹ • f (s • x) := ray_constant hf linear_sel x (hk x) hs (inside x) hxs
  have hom (x : Plane) (t : ℝ) (ht : 0 < t) : m (t • x) = t • m x := by
    let a := k (t • x)
    have ha : 0 < a := hk _
    have hax : (a*t) • x ∈ ball 0 r := by rw [← smul_smul]; exact inside _
    rw [formula x _ (mul_pos ha ht) hax,smul_smul]
    change a⁻¹ • f (a • t • x) = _
    rw [smul_smul, show t*(a*t)⁻¹ = a⁻¹ by field_simp]
  have agree (x) (hx : x ∈ ball 0 r) : m x = f x := by
    simpa using formula x 1 one_pos (by simpa using hx)
  have at_zero (x : Plane) : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0:ℝ)) (𝓝 (0:Plane)) := by
    have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have small (x : Plane) : ∀ᶠ t : ℝ in 𝓝[>] 0, t • x ∈ ball 0 r :=
    at_zero x (ball_mem_nhds _ hr)
  have im : Injective m := by
    intro x y he
    obtain ⟨t,ht,hx,hy⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      ((small x).and (small y))).exists
    apply (smul_right_injective Plane ht.ne')
    exact injB hx hy (by rw [← agree _ hx,← agree _ hy,hom _ _ ht,hom _ _ ht,he])
  have om := open_map_plane cm im
  have m0 : m 0 = 0 := by simp [m,h0]
  have nb := (om univ isOpen_univ).mem_nhds (m0 ▸ mem_image_of_mem m (mem_univ (0:Plane)))
  have surj : Surjective m := by
    intro y
    have hy : ∀ᶠ t : ℝ in 𝓝[>] 0, t • y ∈ m '' univ := at_zero y nb
    obtain ⟨t,ht,x,_,hx⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t) hy).exists
    exact ⟨t⁻¹ • x,by rw [hom _ _ (inv_pos.mpr ht),hx,inv_smul_smul₀ ht.ne']⟩
  let e := (Equiv.ofBijective m ⟨im,surj⟩).toHomeomorphOfContinuousOpen cm om
  have sels (x : Plane) : ∃ L ∈ F, e x = L x := by
    obtain ⟨L,hL,he⟩ := linear_sel _ (inside x)
    exact ⟨L,hL,by change (k x)⁻¹ • f (k x • x) = _; rw [he,map_smul,inv_smul_smul₀ (hk x).ne']⟩
  refine ⟨e,⟨⟨F.image LinearMap.toAffineMap,fun x => ?_⟩,inverse_linear_formulas e F sels⟩,
    mem_of_superset (ball_mem_nhds _ hr) fun x hx => agree x hx⟩
  obtain ⟨L,hL,eq⟩ := sels x
  exact ⟨L.toAffineMap,Finset.mem_image_of_mem _ hL,eq⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
