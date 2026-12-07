/-
Copyright (c) 2025 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson
-/
-- Seed copy (Apache-2.0) of <link removed> @ 339ecc99fdc4bdb68ef248c16da0148dce61a639, file `LeanCondensed/Mathlib/Condensed/Light/Monoidal.lean`.
-- Changed for the derived_solidification_free_CW_homology seed package: C1 module path / no module system. See NOTICE.md in this directory.

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.Condensed.Discrete.Module
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Condensed.Light.Basic
import Mathlib.Condensed.Light.Instances
import Mathlib.Condensed.Light.Monoidal
import Mathlib.Condensed.Light.Small
import Submission.Seed.LeanCondensed.Projects.MonoidalLinear

universe u

noncomputable section

open CategoryTheory

namespace LightCondensed

variable (R : Type u) [CommRing R]

instance : MonoidalPreadditive (LightCondMod.{u} R) :=
  CategoryTheory.Sheaf.monoidalPreadditive _ _

end LightCondensed
