import Submission.ProjectiveSerreExact
import Submission.ProjectiveTwistGenerators
import Submission.ProjectiveFiniteness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  TopologicalSpace Opposite

namespace Submission.ProjectiveSerre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u v

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def cohomologyAddEquivOfIso
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (e : M ≅ P) (degree : ℕ) :
    M.sheaf.H degree ≃+ P.sheaf.H degree where
  toFun := Sheaf.H.map
    ((SheafOfModules.toSheaf
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).map e.hom) degree
  invFun := Sheaf.H.map
    ((SheafOfModules.toSheaf
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).map e.inv) degree
  left_inv x := by
    rw [← Sheaf.H.map_comp_apply]
    simp
  right_inv x := by
    rw [← Sheaf.H.map_comp_apply]
    simp
  map_add' x y := map_add _ x y

variable {ι : Type} [Finite ι]

noncomputable def tensorTwistSumIso (d : ι → ℤ) (n : ℤ) :
    (tensorRight (Submission.ProjectiveSpace.twist R N n)).obj
        (Submission.ProjectiveSpace.twistSum R N d) ≅
      Submission.ProjectiveSpace.twistSum R N (fun i => d i + n) :=
  PreservesCoproduct.iso
      (tensorRight (Submission.ProjectiveSpace.twist R N n))
      (fun i => Submission.ProjectiveSpace.twist R N (d i)) ≪≫
    Limits.Sigma.mapIso (fun i =>
      TwistMultiplication.twistMulIso R N (d i) n)

noncomputable def cokernelKernelIsoOfEpi
    {X : Type u} [Category.{v} X] [Abelian X] {A B : X}
    (f : A ⟶ B) [Epi f] :
    cokernel (kernel.ι f) ≅ B :=
  IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel (kernel.ι f))
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

noncomputable def cokernelCompKernelIsoOfEpi
    {X : Type u} [Category.{v} X] [Abelian X] {A B K : X}
    (f : A ⟶ B) [Epi f] (p : K ⟶ kernel f) [Epi p] :
    cokernel (p ≫ kernel.ι f) ≅ B :=
  cokernelEpiComp p (kernel.ι f) ≪≫ cokernelKernelIsoOfEpi f

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorTwist_isFinitePresentation [IsNoetherianRing R]
    (M : (Submission.ProjectiveSpace.scheme R N).Modules)
    [M.IsFinitePresentation] (n : ℤ) :
    SheafOfModules.IsFinitePresentation
      ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M) := by
  let h := Submission.ProjectiveSpace.exists_epi_sum_twists R N M
  let k := h.choose
  let d := h.choose_spec.choose
  let f := h.choose_spec.choose_spec.choose
  have hf := h.choose_spec.choose_spec.choose_spec
  letI : Epi f := hf
  let K := kernel f
  letI : K.IsFinitePresentation :=
    Submission.ProjectiveSpace.coherent_kernel_sum_twists R N d M f
  let hK := Submission.ProjectiveSpace.exists_epi_sum_twists R N K
  let l := hK.choose
  let e := hK.choose_spec.choose
  let p := hK.choose_spec.choose_spec.choose
  have hp := hK.choose_spec.choose_spec.choose_spec
  letI : Epi p := hp
  let g : Submission.ProjectiveSpace.twistSum R N e ⟶
      Submission.ProjectiveSpace.twistSum R N d :=
    p ≫ kernel.ι f
  let T := tensorRight (Submission.ProjectiveSpace.twist R N n)
  letI : SheafOfModules.IsFinitePresentation
      (T.obj (Submission.ProjectiveSpace.twistSum R N e)) :=
    (SheafOfModules.isFinitePresentation
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).prop_of_iso
        (tensorTwistSumIso R N e n).symm inferInstance
  letI : SheafOfModules.IsFinitePresentation
      (T.obj (Submission.ProjectiveSpace.twistSum R N d)) :=
    (SheafOfModules.isFinitePresentation
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).prop_of_iso
        (tensorTwistSumIso R N d n).symm inferInstance
  letI : PreservesColimit (parallelPair g 0) T :=
    TwistMultiplication.tensorRight_preservesCokernel R N n g
  letI : SheafOfModules.IsFinitePresentation (cokernel (T.map g)) :=
    Submission.Coherence.isFinitePresentation_cokernel (T.map g)
  let ec := (PreservesCokernel.iso T g).symm
  let em := T.mapIso (cokernelCompKernelIsoOfEpi f p)
  exact (SheafOfModules.isFinitePresentation
    (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).prop_of_iso
      (ec ≪≫ em) inferInstance

theorem isZero_of_exact_neighbors
    {S A B C : Type*} [Semiring S]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module S A] [Module S B] [Module S C]
    (f : A →ₗ[S] B) (g : B →ₗ[S] C) (h : Function.Exact f g)
    (hA : IsZero (AddCommGrpCat.of A))
    (hC : IsZero (AddCommGrpCat.of C)) :
    IsZero (AddCommGrpCat.of B) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hA hC ⊢
  constructor
  intro x y
  apply sub_eq_zero.mp
  have hg : g (x - y) = 0 := hC.elim _ _
  obtain ⟨a, ha⟩ := (h (x - y)).mp hg
  calc
    x - y = f a := ha.symm
    _ = f 0 := congrArg f (hA.elim _ _)
    _ = 0 := map_zero f

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem isZero_twistSumCohomology_succ_of_degree_ge
    [IsNoetherianRing R] (d : ι → ℤ)
    (hd : ∀ i, -(N : ℤ) ≤ d i) (p : ℕ) :
    IsZero (AddCommGrpCat.of
      ((Submission.ProjectiveSpace.twistSum R N d).sheaf.H (p + 1))) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  letI (i : ι) : Subsingleton
      ((Submission.ProjectiveSpace.twist R N (d i)).sheaf.H (p + 1)) := by
    have h := Submission.ProjectiveSpace.isZero_twistCohomology_succ_of_degree_ge
      R N (d i) (hd i) p
    rw [AddCommGrpCat.isZero_iff_subsingleton] at h
    exact h
  let e := Submission.ProjectiveSpace.twistSumCohomologyLinearEquiv
    R N d (p + 1)
  exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem isZero_tensorTwistSumCohomology_succ_of_degree_ge
    [IsNoetherianRing R] (d : ι → ℤ) (n : ℤ)
    (hd : ∀ i, -(N : ℤ) ≤ d i + n) (p : ℕ) :
    IsZero (AddCommGrpCat.of
      (((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj
        (Submission.ProjectiveSpace.twistSum R N d)).sheaf.H (p + 1))) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  let target := Submission.ProjectiveSpace.twistSum R N (fun i => d i + n)
  have htarget := isZero_twistSumCohomology_succ_of_degree_ge
    R N (fun i => d i + n) hd p
  rw [AddCommGrpCat.isZero_iff_subsingleton] at htarget
  let e := cohomologyAddEquivOfIso R N (tensorTwistSumIso R N d n) (p + 1)
  exact ⟨fun x y => e.injective (htarget.elim _ _)⟩

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem exists_serre_bound [IsNoetherianRing R]
    (M : (Submission.ProjectiveSpace.scheme R N).Modules)
    [M.IsFinitePresentation] (p : ℕ) :
    ∃ b : ℤ, ∀ n : ℤ, b ≤ n →
      IsZero (AddCommGrpCat.of
        (((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M).sheaf.H
          (p + 1))) := by
  let motive : ℕ → Prop := fun degree =>
    ∀ (P : (Submission.ProjectiveSpace.scheme R N).Modules),
      P.IsFinitePresentation →
        ∃ b : ℤ, ∀ n : ℤ, b ≤ n →
          IsZero (AddCommGrpCat.of
            (((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj P).sheaf.H
              degree))
  have hbase : motive (N + 1) := by
    intro P hP
    refine ⟨0, fun n _ => ?_⟩
    letI : P.IsFinitePresentation := hP
    letI : SheafOfModules.IsFinitePresentation
        ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj P) :=
      tensorTwist_isFinitePresentation R N P n
    exact Submission.ProjectiveSpace.vanishing_above_dimension
      R N ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj P)
        (N + 1) (by omega)
  have hstep :
      ∀ k, 0 < k → k < N + 1 → motive (k + 1) → motive k := by
    intro k hkpos hk ih P hP
    letI : P.IsFinitePresentation := hP
    obtain ⟨m, d, f, hf⟩ :=
      Submission.ProjectiveSpace.exists_epi_sum_twists R N P
    letI : Epi f := hf
    let K := kernel f
    have hK : K.IsFinitePresentation :=
      Submission.ProjectiveSpace.coherent_kernel_sum_twists R N d P f
    letI : K.IsFinitePresentation := hK
    obtain ⟨bK, hbK⟩ := ih K hK
    let bE : ℤ := ∑ i, |-(N : ℤ) - d i|
    let b := max bK bE
    refine ⟨b, fun n hn => ?_⟩
    have hnK : bK ≤ n := le_trans (le_max_left _ _) hn
    have hnE : bE ≤ n := le_trans (le_max_right _ _) hn
    have hd (i : Fin m) : -(N : ℤ) ≤ d i + n := by
      have hsingle :
          |-(N : ℤ) - d i| ≤ ∑ j, |-(N : ℤ) - d j| := by
        exact Finset.single_le_sum
          (fun j _ => abs_nonneg (-(N : ℤ) - d j))
          (Finset.mem_univ i)
      have hbound : -(N : ℤ) - d i ≤ bE :=
        le_trans (le_abs_self (-(N : ℤ) - d i)) hsingle
      omega
    let T := tensorRight (Submission.ProjectiveSpace.twist R N n)
    have hE :
        IsZero (AddCommGrpCat.of
          ((T.obj (Submission.ProjectiveSpace.twistSum R N d)).sheaf.H k)) := by
      have hzero :=
        isZero_tensorTwistSumCohomology_succ_of_degree_ge
          R N d n hd (k - 1)
      have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [← hk]
      exact hzero
    have hTK :
        IsZero (AddCommGrpCat.of ((T.obj K).sheaf.H (k + 1))) :=
      hbK n hnK
    letI : T.PreservesHomology :=
      TwistMultiplication.tensorRight_preservesHomology R N n
    letI : PreservesLimit (parallelPair f 0) T :=
      Functor.PreservesHomology.preservesKernel T f
    let eK := cohomologyAddEquivOfIso R N
      (PreservesKernel.iso T f) (k + 1)
    have hker :
        IsZero (AddCommGrpCat.of ((kernel (T.map f)).sheaf.H (k + 1))) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton] at hTK ⊢
      exact ⟨fun x y => eK.symm.injective (hTK.elim _ _)⟩
    letI := Submission.ProjectiveSpace.cohomologyModule R N
      (T.obj (Submission.ProjectiveSpace.twistSum R N d)) k
    letI := Submission.ProjectiveSpace.cohomologyModule R N (T.obj P) k
    letI := Submission.ProjectiveSpace.cohomologyModule R N
      (kernel (T.map f)) (k + 1)
    exact isZero_of_exact_neighbors
      (Submission.ProjectiveSpace.cohomologyMapLinear R N (T.map f) k)
      (Submission.ProjectiveSpace.kernelConnectingLinearMap R N (T.map f) k)
      (Submission.ProjectiveSpace.kernel_cohomology_exact R N (T.map f) k)
      hE hker
  by_cases hdegree : p + 1 ≤ N + 1
  · have h : motive (p + 1) := Nat.decreasingInduction'
      (m := p + 1) (n := N + 1)
      (fun k hk hpk ih =>
        hstep k (lt_of_lt_of_le (by omega : 0 < p + 1) hpk) hk ih)
      hdegree hbase
    exact h M inferInstance
  · refine ⟨0, fun n _ => ?_⟩
    letI : SheafOfModules.IsFinitePresentation
        ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M) :=
      tensorTwist_isFinitePresentation R N M n
    exact Submission.ProjectiveSpace.vanishing_above_dimension
      R N ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M)
        (p + 1) (by omega)

/-- Serre's vanishing exponent for a coherent sheaf on projective space. -/
theorem exists_serre_exponent [IsNoetherianRing R]
    (M : (Submission.ProjectiveSpace.scheme R N).Modules)
    [M.IsFinitePresentation] :
    ∃ b : ℤ, ∀ n : ℤ, b ≤ n → ∀ p : ℕ,
      IsZero (AddCommGrpCat.of
        (((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M).sheaf.H
          (p + 1))) := by
  choose b hb using fun p => exists_serre_bound R N M p
  refine ⟨∑ p : Fin (N + 1), |b p|, fun n hn p => ?_⟩
  by_cases hp : p < N + 1
  · let i : Fin (N + 1) := ⟨p, hp⟩
    have hsingle : |b i| ≤ ∑ q : Fin (N + 1), |b q| := by
      simpa using Finset.single_le_sum
        (f := fun q : Fin (N + 1) => |b q.1|)
        (s := Finset.univ) (a := i)
        (fun q _ => abs_nonneg (b q.1)) (Finset.mem_univ i)
    have hbound : b p ≤ n :=
      le_trans (le_trans (le_abs_self (b p)) hsingle) hn
    exact hb p n hbound
  · letI : SheafOfModules.IsFinitePresentation
        ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M) :=
      tensorTwist_isFinitePresentation R N M n
    exact Submission.ProjectiveSpace.vanishing_above_dimension
      R N ((tensorRight (Submission.ProjectiveSpace.twist R N n)).obj M)
        (p + 1) (by omega)

end

end Submission.ProjectiveSerre
