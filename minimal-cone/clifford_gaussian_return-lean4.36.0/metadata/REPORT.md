# Dual-Kernel Verification Report — `clifford-gaussian-return` (`lt-clifford_gaussian_return-k1`)

- **Result**: **proved** (**Dual-Kernel `ACCEPTED`** — Lean 4 Default Kernel + External Rust Checker `nanoda`)
- **Target Theorem**: `clifford_gaussian_return` ([`Challenge.lean`](../Challenge.lean), [`ChallengeDeps.lean`](../ChallengeDeps.lean), [`Solution.lean`](../Solution.lean))
- **Root Gate Commit**: `b3ee30da9fa6f5b1e3454238c2b3e85022132294` (root assembly `99693df47dc1cdf6c4f3122816c26c03b330ecb6`, split `s001`)
- **Recorded toolchain**: `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e50826f6c2c276fa77ddba0318a9198a77`
- **Package**: `minimal-cone/clifford_gaussian_return-lean4.36.0/`
- **Trusted checker profile**: `trusted-v20-nofloor`

The archived log and result retain the original Mathlib revision. It differs from the [Lake manifest](../lake-manifest.json) pin `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` after the first eight characters. The archived run does not establish a replay at that exact pin.

---

## 1. Pruned Transitive Deliverable Closure

The archived package exports the exact transitive import closure reachable from `Solution.lean` -> `Submission.lean` -> `Submission/Obl/Root.lean` at commit `b3ee30da9fa6f5b1e3454238c2b3e85022132294`, omitting all unimported superseded/backup decomposition branches:

| Scope | `.lean` Files | Lines | Notes |
| :--- | ---: | ---: | :--- |
| Frozen Specification (`Challenge.lean`, `ChallengeDeps.lean`, `Solution.lean`, `WorkspaceTest.lean`) | `4` | `523` | Unmodified (`protected.sha256` verified) |
| Entry & Helpers (`Submission.lean`, `Submission/Helpers.lean`) | `2` | `10` | Exact `Submission.clifford_gaussian_return` re-export |
| Verified Shared Library (`Submission/Lib/**`) | `303` | `59,666` | `0` `sorry`, `0` custom axioms |
| Verified Proof Obligations (`Submission/Obl/Root.lean` + `727` `Submission/Obl/**` modules) | `728` | `130,508` | `0` `sorry`, `0` custom axioms |
| **Deliverable Closure (`Solution.lean` + `Submission.lean` + `Submission/**`)** | **`1,034`** | **`190,201`** | **`0` unimported backup stubs** |
| **Total Package `.lean` Files** | **`1,037`** | **`190,707`** | Includes `Challenge.lean`, `ChallengeDeps.lean`, `WorkspaceTest.lean` |

### Static Guard Verification
- **`MANIFEST.sha256` & `protected.sha256`**: `OK` (`12 / 12` protected files byte-identical).
- **`fingerprint.py forbidden`** across all `1,033` `Submission*` files: `OK` (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `@[extern]`).

---

## 2. Parallel Dual-Kernel (`Lean 4 || nanoda`) Verification Summary

Both independent proof kernels replayed and accepted `Solution` (`clifford_gaussian_return`) in parallel (`458.0s` total parallel replay wallclock after `lake build Challenge Solution`):

| Verification Stage | Tool / Kernel | Exit Code | Wall Time | Verified Output / Metrics |
| :--- | :--- | ---: | ---: | :--- |
| Full Package Build | `lake build Challenge Solution` (`v4.36.0`) | `0` | `2708.88s` | All `1,036` target modules built cleanly |
| Statement & Axiom Audit | `lean AxiomProbe.lean` (`#check` + `#print axioms`) | `0` | `96.10s` | Exact match with `Challenge.lean`; `[propext, Classical.choice, Quot.sound]` |
| Lean 4 Kernel Replay | `leanchecker Solution` (`v4.36.0`) | `0` | `355.17s` | Full environment replay (`12,166` modules, `93,450` reachable constants), `0` errors |
| Proof Graph Export | `lean4export Solution` (`c265fa43d7393747`) | `0` | `181.16s` | `1,191,481,179` bytes (`1.19 GB`, `21,545,211` lines) |
| External Rust Kernel | `nanoda-t` (`nanoda_bin 0.4.17`, `ae36bb873e49f768`, 16t) | `0` | `242.61s` | `Checked 94651 declarations with no errors`; `unpermitted_axiom_hard_error: true` |

### `nanoda` Pretty-Printed Target Declaration & Axioms

`nanoda-t` (`pp_declars: ["clifford_gaussian_return"]`, `print_axioms: true`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`) independently reconstructed and verified:

```text
theorem clifford_gaussian_return :
  Exists
    (fun (f : CliffordGaussianReturn.X → Real) =>
    Exists
      (fun (k₀ : Nat) =>
      Exists
        (fun (B : (forall (k : Nat), CliffordGaussianReturn.W k → Real)) =>
        Exists
          (fun (g : Nat → CliffordGaussianReturn.X → Real) =>
          And (CliffordGaussianReturn.disk f)
            (And (LE.le (OfNat.ofNat 2) k₀)
              (And
                (forall (k : Nat),
                GE.ge k k₀ → And (CliffordGaussianReturn.cone k (B k))
                  (And (ContDiff Real (WithTop.some Top.top) (g k))
                    (forall (x : CliffordGaussianReturn.X),
                    And (Iff (Eq (g k x) (OfNat.ofNat 0)) (Eq (B k (CliffordGaussianReturn.chart k x)) (OfNat.ofNat 0)))
                      (Iff (LT.lt (g k x) (OfNat.ofNat 0))
                        (LT.lt (B k (CliffordGaussianReturn.chart k x)) (OfNat.ofNat 0))))))
                (And
                  (And (LT.lt (CliffordGaussianReturn.gaussianArea f) Top.top)
                    (Filter.Tendsto (fun (k : Nat) => CliffordGaussianReturn.sphereArea k (B k)) Filter.atTop
                      (nhds (CliffordGaussianReturn.gaussianArea f))))
                  (forall (C : Set CliffordGaussianReturn.X) (a._@._internal._hyg.0 : IsCompact C) (j : Nat)
                    (ε : Real),
                  LT.lt (OfNat.ofNat 0) ε → Exists
                    (fun (K : Nat) =>
                    forall (k : Nat) (a._@._internal._hyg.0 : GE.ge k K) (x : CliffordGaussianReturn.X),
                    Membership.mem C x → LT.lt
                      (Norm.norm (HSub.hSub (iteratedFDeriv Real j (g k) x) (iteratedFDeriv Real j f x))) ε))))))))) :=
  _

axiom propext {a b : Prop} : Iff a b → Eq a b
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
```

---

## 3. Primary Root Deductive Spine (`s001`)

- **`root`** (`Submission/Obl/Root.lean`) — **accepted** at `b3ee30da9fa6f5b1e3454238c2b3e85022132294`
  - **`o001`** (`Clifford.gaussianProfile`, `Submission/Obl/Clifford__gaussianProfile.lean`) — **accepted**: $l = 0$ Gaussian shrinking disk profile $H$ (`Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H`).
  - **`o002`** (`Clifford.continueProfile`, `Submission/Obl/Clifford__continueProfile.lean`) — **accepted**: Uniform Fichera–Keldysh degenerate-elliptic Bernstein continuation to minimal cone profiles $P_k$ (`Solves (scale k) (P k)`) for all $k \ge N \ge 2$ with `SliceConvergence P H`.
  - **`o003`** (`Clifford.radialParametrizations`, `Submission/Obl/Clifford__radialParametrizations.lean`) — **accepted**: Global norm-preserving diffeomorphic radial parametrizations $J$ and $A_k$ with `ParamConvergence A J`.
  - **`o004`** (`Clifford.areaFormulas`, `Submission/Obl/Clifford__areaFormulas.lean`) — **accepted**: Exact Hausdorff area identities `gaussianArea (slice H) = diskMean J` and `sphereArea k (coneFn k H) = linkMean k J`.
  - **`o005`** (`Clifford.coneMoment`, `Submission/Obl/Clifford__coneMoment.lean`) — **accepted**: Intrinsic minimal-cone divergence bound `MomentBound k J` preventing exterior collar/neck mass loss as $k \to \infty$.

FINAL VERDICT: **ACCEPTED** (`Lean 4` + `nanoda`)
