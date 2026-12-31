import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.DifferentialSquareZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfCochainIsomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.TwistCohomologyComparison
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfProduct
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.PresentationKernelFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.StructureSheafProjective
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.MonExp Twist.negSupp Twist.Mon Twist.Mon.incl Twist.Mon.incl_injective Idx Idx.img Idx.card_img Idx.face Idx.img_face_subset Twist.faceRes Twist.cochain Twist.d Twist.d_apply Twist.H"
p2m_open "ProjSpaceCech"

section Homotopy

variable {n : ℕ}

namespace Twist p2m_export "ProjSpaceCech.Twist" "MonExp negSupp Mon Mon.incl Mon.incl_injective faceRes cochain d d_apply H" end Twist
variable (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeff {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) : R :=
  if h : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
    then f s ⟨a, h⟩ else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_eq {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.Mon n d (Idx.img n s)) :
    Twist.coeff R d f s a.1 = f s a := by
  rcases a with ⟨a, ha⟩
  rw [Twist.coeff, dite_eq_left ha]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_of_not {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n)
    (h : ¬ Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d f s a = 0 := by
  rw [Twist.coeff, dite_eq_right (fun h' => h h'.2)]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_add {i : ℕ} (f g : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (f + g) s a
      = Twist.coeff R d f s a + Twist.coeff R d g s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.add_apply, Finsupp.add_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_smul {i : ℕ} (r : R) (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (r • f) s a = r • Twist.coeff R d f s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.smul_apply, Finsupp.smul_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.ext_coeff {i : ℕ} {f g : Twist.cochain R n d i}
    (h : ∀ s a, Twist.coeff R d f s a = Twist.coeff R d g s a) :
    f = g :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.ext_coeff R d h

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.d R n d i f) s a
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Twist.coeff R d f (Idx.face n s j) a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_d R d f s a

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_piSingle {i : ℕ} (s₀ : Idx n i)
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (Pi.single s₀ (Finsupp.single b₀ r)) s a
      = if s = s₀ ∧ a = b₀.1 then r else 0 :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_piSingle R d s₀ b₀ r s a

end Homotopy

section Hj

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.hj (j₁ : Fin (n + 1)) (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  LinearMap.pi fun s =>
    if hj : j₁ ∉ Idx.img n s then
      ((-1 : ℤ) ^ (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.insPos s j₁ hj : ℕ)) •
        ((Finsupp.lcomapDomain
            (Twist.Mon.incl n d (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.img_subset_altInsert s j₁ hj))
            (Twist.Mon.incl_injective n d _)).comp
          (LinearMap.proj (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.altInsert s j₁ hj)))
    else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homotopy_apply_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (hmem : j₁ ∈ Idx.img n s) :
    Twist.hj R d j₁ i f s = 0 := by
  simp only [Twist.hj, LinearMap.pi_apply, dite_eq_right (not_not.mpr hmem),
    LinearMap.zero_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hmem : j₁ ∈ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a = 0 :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_homotopy_of_mem R d j₁ f s a hmem

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hjs : j₁ ∉ Idx.img n s)
    (ha : Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a
      = ((-1 : ℤ) ^ (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.insPos s j₁ hjs : ℕ)) •
          Twist.coeff R d f (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.altInsert s j₁ hjs) a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_homotopy R d j₁ f s a hjs ha

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_zero {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) :
    Twist.coeff R d (0 : Twist.cochain R n d i) s a = 0 := by
  rw [Twist.coeff]; split_ifs <;> simp [Finsupp.zero_apply]

end Hj

section DhHd

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d_homotopy_add_homotopy_d (j₁ : Fin (n + 1)) (i : ℕ)
    (s : Idx n (i + 1)) (a : Twist.MonExp n)
    (hsub : Twist.negSupp n a ⊆ Idx.img n s)
    (haj : j₁ ∉ Twist.negSupp n a)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d
        (Twist.d R n d i (Twist.hj R d j₁ i f)) s a
      + Twist.coeff R d
          (Twist.hj R d j₁ (i + 1) (Twist.d R n d (i + 1) f)) s a
      = Twist.coeff R d f s a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_d_homotopy_add_homotopy_d R d j₁ i s a hsub haj f

end DhHd

section Homot

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeffL {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) : Twist.cochain R n d i →ₗ[R] R where
  toFun f := Twist.coeff R d f s a
  map_add' f g := Twist.coeff_add R d f g s a
  map_smul' r f := Twist.coeff_smul R d r f s a

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.homot (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  ∑ s' : Idx n (i + 1),
    (Finsupp.lsum ℕ fun b =>
      if hb : Twist.negSupp n b.1 ≠ Finset.univ then
        (Twist.hj R d (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.posMin b.1 hb) i).comp
          ((LinearMap.single R _ s').comp (Finsupp.lsingle b))
      else 0).comp
    (LinearMap.proj s')

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homot_basis {i : ℕ} (s₀ : Idx n (i + 1))
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R) :
    Twist.homot R d i (Pi.single s₀ (Finsupp.single b₀ r))
      = if hb : Twist.negSupp n b₀.1 ≠ Finset.univ then
          Twist.hj R d (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.posMin b₀.1 hb) i
            (Pi.single s₀ (Finsupp.single b₀ r)) else 0 :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.homot_basis R d s₀ b₀ r

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_homot {i : ℕ} (t : Idx n i)
    (a : Twist.MonExp n) (hsub : Twist.negSupp n a ⊆ Idx.img n t)
    (hne : Twist.negSupp n a ≠ Finset.univ)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d (Twist.homot R d i f) t a
      = Twist.coeff R d
          (Twist.hj R d (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.posMin a hne) i f) t a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.coeff_homot R d t a hsub hne f

end Homot

end ProjSpaceCech

theorem _root_.ProjSpaceCech.Twist.subsingleton_cohomology_succ_of_le (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {i : ℕ}
    (hi : i + 2 ≤ n) : Subsingleton (ProjSpaceCech.Twist.H R n d (i + 1)) :=
  FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.subsingleton_cohomology_succ_of_le (n := n) R d hi

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le
end FermatProofs
end
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_lt

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.cochain_subsingleton_of_lt Twist.H"
p2m_open "ProjSpaceCech"

section Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

namespace Twist p2m_export "ProjSpaceCech.Twist" "d cochain_subsingleton_of_lt H" end Twist
end Cohomology

end ProjSpaceCech

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_of_lt
end FermatProofs
end
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.MonExp Twist.negSupp Twist.mem_negSupp Twist.Mon Twist.Mon.incl Twist.Mon.incl_injective Twist.Sec Idx Idx.img Idx.card_img Idx.face Idx.img_face_subset Twist.faceRes Twist.cochain Twist.d Twist.d_apply Twist.cochain_subsingleton_of_lt Twist.H Twist.subsingleton_cohomology_succ_of_le"
p2m_open "ProjSpaceCech"

section Homotopy

variable {n : ℕ}

namespace Twist p2m_export "ProjSpaceCech.Twist" "MonExp negSupp mem_negSupp Mon Mon.incl Mon.incl_injective Sec faceRes cochain d d_apply cochain_subsingleton_of_lt H subsingleton_cohomology_succ_of_le" end Twist
variable (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeff {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) : R :=
  if h : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
    then f s ⟨a, h⟩ else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_eq {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.Mon n d (Idx.img n s)) :
    Twist.coeff R d f s a.1 = f s a := by
  rcases a with ⟨a, ha⟩
  rw [Twist.coeff, dite_eq_left ha]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_of_not {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n)
    (h : ¬ Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d f s a = 0 := by
  rw [Twist.coeff, dite_eq_right (fun h' => h h'.2)]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_add {i : ℕ} (f g : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (f + g) s a
      = Twist.coeff R d f s a + Twist.coeff R d g s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.add_apply, Finsupp.add_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_smul {i : ℕ} (r : R) (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (r • f) s a = r • Twist.coeff R d f s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.smul_apply, Finsupp.smul_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.ext_coeff {i : ℕ} {f g : Twist.cochain R n d i}
    (h : ∀ s a, Twist.coeff R d f s a = Twist.coeff R d g s a) :
    f = g :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.ext_coeff R d h

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.d R n d i f) s a
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Twist.coeff R d f (Idx.face n s j) a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff_d R d f s a

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_piSingle {i : ℕ} (s₀ : Idx n i)
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (Pi.single s₀ (Finsupp.single b₀ r)) s a
      = if s = s₀ ∧ a = b₀.1 then r else 0 :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff_piSingle R d s₀ b₀ r s a

end Homotopy

section Hj

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.hj (j₁ : Fin (n + 1)) (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  LinearMap.pi fun s =>
    if hj : j₁ ∉ Idx.img n s then
      ((-1 : ℤ) ^ (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.insPos s j₁ hj : ℕ)) •
        ((Finsupp.lcomapDomain
            (Twist.Mon.incl n d (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.img_subset_altInsert s j₁ hj))
            (Twist.Mon.incl_injective n d _)).comp
          (LinearMap.proj (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.altInsert s j₁ hj)))
    else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homotopy_apply_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (hmem : j₁ ∈ Idx.img n s) :
    Twist.hj R d j₁ i f s = 0 := by
  simp only [Twist.hj, LinearMap.pi_apply, dite_eq_right (not_not.mpr hmem),
    LinearMap.zero_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hmem : j₁ ∈ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a = 0 :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff_homotopy_of_mem R d j₁ f s a hmem

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hjs : j₁ ∉ Idx.img n s)
    (ha : Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a
      = ((-1 : ℤ) ^ (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.insPos s j₁ hjs : ℕ)) •
          S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff R d f (FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.altInsert s j₁ hjs) a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff_homotopy R d j₁ f s a hjs ha

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_zero {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) :
    Twist.coeff R d (0 : Twist.cochain R n d i) s a = 0 := by
  rw [Twist.coeff]; split_ifs <;> simp [Finsupp.zero_apply]

end Hj

section DhHd

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d_homotopy_add_homotopy_d (j₁ : Fin (n + 1)) (i : ℕ)
    (s : Idx n (i + 1)) (a : Twist.MonExp n)
    (hsub : Twist.negSupp n a ⊆ Idx.img n s)
    (haj : j₁ ∉ Twist.negSupp n a)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d
        (Twist.d R n d i (Twist.hj R d j₁ i f)) s a
      + Twist.coeff R d
          (Twist.hj R d j₁ (i + 1) (Twist.d R n d (i + 1) f)) s a
      = Twist.coeff R d f s a :=
  _root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.ProjSpaceCech.Twist.coeff_d_homotopy_add_homotopy_d R d j₁ i s a hsub haj f

end DhHd

section HN

variable {m : ℕ} (R : Type u) [CommRing R] (d : ℤ)

open FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech (Twist.basis_mem_range Twist.eq_sfull Twist.sfull)
p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_top_of_neg_le (hd : -((m : ℤ) + 1) ≤ d) :
    Subsingleton (Twist.H R (m + 1) d (m + 1)) := by
  dsimp only [Twist.H]
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨f, hf⟩
  rw [Submodule.mem_comap]
  change f ∈ LinearMap.range (Twist.d R (m + 1) d m)
  have hfeq : f = Pi.single (Twist.sfull (m := m)) (f Twist.sfull) := by
    funext s; rw [Twist.eq_sfull s, Pi.single_eq_same]
  set L : Twist.Sec R (m + 1) d (Idx.img (m + 1) Twist.sfull)
      →ₗ[R] Twist.cochain R (m + 1) d (m + 1) :=
    LinearMap.single R (fun s => Twist.Sec R (m + 1) d (Idx.img (m + 1) s)) (Twist.sfull (m := m)) with hL
  have hfL : f = L (f Twist.sfull) := by rw [hL, LinearMap.single_apply]; exact hfeq
  rw [hfL, ← Finsupp.sum_single (f Twist.sfull), map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun b _ => ?_
  rw [hL, LinearMap.single_apply]
  refine Twist.basis_mem_range R d b ?_ _
  intro hall
  have hneg : ∀ k, b.1 k < 0 := fun k =>
    (Twist.mem_negSupp (m + 1)).mp (by rw [hall]; exact Finset.mem_univ k)
  have hsum : ∑ k, b.1 k = d := b.2.1
  have hle : ∑ k, b.1 k ≤ ∑ _k : Fin (m + 2), (-1 : ℤ) :=
    Finset.sum_le_sum fun k _ => by have := hneg k; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, nsmul_eq_mul, mul_one] at hle
  push_cast at hle
  omega

end HN

section NegLe

variable (R : Type u) [CommRing R]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_of_neg_le' (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (Twist.H R n d i) := by
  by_cases hin : n < i
  · exact FermatProofs.S_ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist.subsingleton_cohomology_of_lt R n d hin
  rcases n with _ | m
  · exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) hin
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rcases Nat.lt_or_ge (j + 1) (m + 1) with hlt | hge
    · exact Twist.subsingleton_cohomology_succ_of_le R (m + 1) d (i := j) (by omega)
    · obtain rfl : j = m := by omega
      exact Twist.subsingleton_cohomology_top_of_neg_le R d (m := j) (by push_cast at hd; omega)

end NegLe

end ProjSpaceCech

theorem _root_.ProjSpaceCech.Twist.subsingleton_cohomology_of_neg_le (R : Type u) [CommRing R] (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (ProjSpaceCech.Twist.H R n d i) :=
  ProjSpaceCech.Twist.subsingleton_cohomology_of_neg_le' R n hd hi

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le
end FermatProofs
end
section
namespace FermatProofs.CechVanishingShortExact

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Idx Idx.img GradedModule GradedModule.monMul GradedModule.monMul_add_apply GradedModule.monMul_mem_grade GradedModule.Frac GradedModule.Frac.supp_add GradedModule.sec GradedModule.sec.mk GradedModule.sec_mk_eq GradedModule.cochain GradedModule.d GradedModule.H GradedModule.Hom GradedModule.Hom.map_monMul GradedModule.Hom.secMap GradedModule.Hom.cochainMap GradedModule.Hom.cochainMap_comm GradedModule.Hom.cochainMapKer GradedModule.Presentation GradedModule.Presentation.kerIncl GradedModule.d_sq"
p2m_open "ProjSpaceCech"

section SES

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}
variable (σ : GradedModule.Presentation D)

local notation "ιC" => GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)
local notation "πC" => GradedModule.Hom.cochainMap σ.hom

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "monMul monMul_add_apply monMul_mem_grade Frac Frac.supp_add sec sec.mk sec_mk_eq cochain d H Hom Hom.map_monMul Hom.secMap Hom.cochainMap Hom.cochainMap_comm Hom.cochainMapKer Presentation Presentation.kerIncl mk grade d_sq" end GradedModule
namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "monMul monMul_add_apply monMul_mem_grade Frac Frac.supp_add sec sec.mk sec_mk_eq cochain d H Hom Hom.map_monMul Hom.secMap Hom.cochainMap Hom.cochainMap_comm Hom.cochainMapKer Presentation Presentation.kerIncl mk grade d_sq" namespace Presentation p2m_export "ProjSpaceCech.GradedModule.Presentation" "F K ker kerIncl surj mk hom" end GradedModule.Presentation
open FermatProofs.CechFiniteOfShortExact.ProjSpaceCech (GradedModule.ker_delta0_le)
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

theorem _root_.ProjSpaceCech.GradedModule.Presentation.subsingleton_cohomology_of_shortExact (i : ℕ)
    (hF : Subsingleton (GradedModule.H σ.F i))
    (hK : Subsingleton (GradedModule.H σ.ker (i + 1))) :
    Subsingleton (GradedModule.H D i) := by
  classical
  have hlift : ∀ z : ↥(LinearMap.ker (GradedModule.d D i)),
      ∃ y, GradedModule.Hom.cochainMapKer σ.hom i y = z := fun z =>
    GradedModule.ker_delta0_le σ i (LinearMap.mem_ker.mpr (@Subsingleton.elim _ hK _ _))
  rcases i with _ | j
  · change Subsingleton ↥(LinearMap.ker (GradedModule.d D 0))
    change Subsingleton ↥(LinearMap.ker (GradedModule.d σ.F 0)) at hF
    refine ⟨fun z₁ z₂ => ?_⟩
    obtain ⟨y₁, rfl⟩ := hlift z₁
    obtain ⟨y₂, rfl⟩ := hlift z₂
    rw [@Subsingleton.elim _ hF y₁ y₂]
  · dsimp only [GradedModule.H]
    dsimp only [GradedModule.H] at hF
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at hF
    intro z
    obtain ⟨y, rfl⟩ := hlift z
    have hy := hF y
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hy ⊢
    obtain ⟨w, hw⟩ := hy
    refine ⟨GradedModule.Hom.cochainMap σ.hom j w, ?_⟩
    have hc := LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm σ.hom j) w
    simp only [LinearMap.comp_apply, hw] at hc
    rw [hc]
    rfl

end SES

end ProjSpaceCech

end
end CechVanishingShortExact
end FermatProofs
end
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_subsingleton_cohomology_shift_of_isFG

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "GradedModule GradedModule.sec GradedModule.H GradedModule.subsingleton_cohomology_of_lt GradedModule.freeGrade GradedModule.shift GradedModule.pi GradedModule.FD GradedModule.Hom GradedModule.Hom.secMap GradedModule.Hom.cochainMap GradedModule.Presentation GradedModule.IsFinitelyGeneratedGradedModule GradedModule.Presentation.F GradedModule.Presentation.ker Twist.subsingleton_cohomology_of_neg_le GradedModule.cohomologyMap_bijective_of_cochainMap_bijective GradedModule.nonempty_HEquiv_FD GradedModule.nonempty_HEquiv_pi GradedModule.Presentation.subsingleton_cohomology_of_shortExact GradedModule.Presentation.ker_isFG"
p2m_open "ProjSpaceCech"

section SerreVanishing

variable {R : Type u} [CommRing R] {n : ℕ}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "sec d H subsingleton_cohomology_of_lt freeGrade shift pi FD Hom Hom.secMap Hom.cochainMap Presentation IsFinitelyGeneratedGradedModule Presentation.F Presentation.ker M grade xMul_comm cohomologyMap_bijective_of_cochainMap_bijective nonempty_HEquiv_FD nonempty_HEquiv_pi Presentation.subsingleton_cohomology_of_shortExact Presentation.ker_isFG" end GradedModule
p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.subsingleton_H_pi_FD {ι : Type} [Fintype ι] (e : ι → ℤ) {i : ℕ} (hi : 1 ≤ i)
    (he : ∀ k, -(n : ℤ) ≤ e k) :
    Subsingleton (GradedModule.H (GradedModule.pi (fun k => GradedModule.FD R n (e k))) i) := by
  obtain ⟨epi⟩ := GradedModule.nonempty_HEquiv_pi (fun k => GradedModule.FD R n (e k)) i
  have : ∀ k, Subsingleton (GradedModule.H (GradedModule.FD R n (e k)) i) := fun k => by
    obtain ⟨eFD⟩ := GradedModule.nonempty_HEquiv_FD R n (e k) i
    have := Twist.subsingleton_cohomology_of_neg_le R n (he k) hi
    exact eFD.symm.toEquiv.subsingleton
  exact epi.toEquiv.subsingleton

variable {M : GradedModule R n}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "sec d H subsingleton_cohomology_of_lt freeGrade shift pi FD Hom Hom.secMap Hom.cochainMap Presentation IsFinitelyGeneratedGradedModule Presentation.F Presentation.ker M grade xMul_comm cohomologyMap_bijective_of_cochainMap_bijective nonempty_HEquiv_FD nonempty_HEquiv_pi Presentation.subsingleton_cohomology_of_shortExact Presentation.ker_isFG" namespace Presentation p2m_export "ProjSpaceCech.GradedModule.Presentation" "F K ker d₀ surj J hom subsingleton_cohomology_of_shortExact ker_isFG" end GradedModule.Presentation
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

private def _root_.ProjSpaceCech.GradedModule.Presentation.shiftP (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Presentation (GradedModule.shift M d) where
  J := σ.J
  d₀ := fun k => σ.d₀ k + d
  hom :=
    { toLinearMap := σ.hom.toLinearMap
      mem_grade := fun c m hm => by
        change σ.hom.toLinearMap m ∈ M.grade (c + d)
        refine σ.hom.mem_grade (c + d) m ?_
        intro k hk
        have h := hm k hk
        change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d)) at h
        change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k)
        rwa [show c + d + σ.d₀ k = c + (σ.d₀ k + d) by ring]
      xMul_comm := fun j => LinearMap.ext fun m => LinearMap.congr_fun (σ.hom.xMul_comm j) m }
  surj := fun c m hm => by
    obtain ⟨m', hm', h⟩ := σ.surj (c + d) m hm
    refine ⟨m', fun k hk => ?_, h⟩
    have h' := hm' k hk
    change m' k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k) at h'
    change m' k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d))
    rwa [show c + (σ.d₀ k + d) = c + d + σ.d₀ k by ring]

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.shiftP"
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

private def _root_.ProjSpaceCech.GradedModule.Presentation.kerToShift (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Hom (GradedModule.Presentation.ker (σ.shiftP d)) (GradedModule.shift σ.ker d) where
  toLinearMap := LinearMap.id
  mem_grade := fun c m hm => by
    refine ⟨fun k hk => ?_, hm.2⟩
    have h := hm.1 k hk
    change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d)) at h
    change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k)
    rwa [show c + d + σ.d₀ k = c + (σ.d₀ k + d) by ring]
  xMul_comm := fun _ => rfl

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.kerToShift"
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
private def _root_.ProjSpaceCech.GradedModule.Presentation.shiftToKer (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Hom (GradedModule.shift σ.ker d) (GradedModule.Presentation.ker (σ.shiftP d)) where
  toLinearMap := LinearMap.id
  mem_grade := fun c m hm => by
    refine ⟨fun k hk => ?_, hm.2⟩
    have h := hm.1 k hk
    change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k) at h
    change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d))
    rwa [show c + (σ.d₀ k + d) = c + d + σ.d₀ k by ring]
  xMul_comm := fun _ => rfl

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.shiftToKer"
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.secMap_shiftToKer_kerToShift (σ : GradedModule.Presentation M) (d : ℤ)
    (I : Finset (Fin (n + 1))) (q : GradedModule.sec (GradedModule.Presentation.ker (σ.shiftP d)) I) :
    GradedModule.Hom.secMap (σ.shiftToKer d) I (GradedModule.Hom.secMap (σ.kerToShift d) I q) = q := by
  obtain ⟨x⟩ := q; rfl

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.secMap_kerToShift_shiftToKer (σ : GradedModule.Presentation M) (d : ℤ)
    (I : Finset (Fin (n + 1))) (q : GradedModule.sec (GradedModule.shift σ.ker d) I) :
    GradedModule.Hom.secMap (σ.kerToShift d) I (GradedModule.Hom.secMap (σ.shiftToKer d) I q) = q := by
  obtain ⟨x⟩ := q; rfl

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.cochainMap_kerToShift_bijective (σ : GradedModule.Presentation M) (d : ℤ)
    (i : ℕ) : Function.Bijective (GradedModule.Hom.cochainMap (σ.kerToShift d) i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨GradedModule.Hom.cochainMap (σ.shiftToKer d) i, ?_, ?_⟩
  · intro f; funext s
    exact GradedModule.Presentation.secMap_shiftToKer_kerToShift σ d _ (f s)
  · intro f; funext s
    exact GradedModule.Presentation.secMap_kerToShift_shiftToKer σ d _ (f s)

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.subsingleton_cohomology_shift_of_isFG' [IsNoetherianRing R]
    (M : GradedModule R n) (hM : GradedModule.IsFinitelyGeneratedGradedModule M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i →
      Subsingleton (GradedModule.H (GradedModule.shift M d) i) := by
  classical
  have main : ∀ i, 1 ≤ i → ∀ (M' : GradedModule R n), GradedModule.IsFinitelyGeneratedGradedModule M' →
      ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → Subsingleton (GradedModule.H (GradedModule.shift M' d) i) := by
    intro i
    induction i using Nat.strong_decreasing_induction with
    | base =>
      refine ⟨n, fun m hm _ M' _ => ⟨0, fun d _ => ?_⟩⟩
      exact GradedModule.subsingleton_cohomology_of_lt (GradedModule.shift M' d) hm
    | step i IH =>
      intro hi M' hM'
      obtain ⟨σ⟩ := hM'
      obtain ⟨dK, hdK⟩ := IH (i + 1) (Nat.lt_succ_self i) (by omega) σ.ker
        (GradedModule.Presentation.ker_isFG σ)
      refine ⟨max (-(n : ℤ) + ∑ k, |σ.d₀ k|) dK, fun d hd => ?_⟩
      have hdF : ∀ k, -(n : ℤ) ≤ σ.d₀ k + d := fun k => by
        have h1 : |σ.d₀ k| ≤ ∑ j, |σ.d₀ j| :=
          Finset.single_le_sum (f := fun j => |σ.d₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        have h2 : -σ.d₀ k ≤ |σ.d₀ k| := neg_le_abs _
        have h3 := le_of_max_le_left hd
        linarith
      have hF : Subsingleton (GradedModule.H (GradedModule.Presentation.F (σ.shiftP d)) i) :=
        GradedModule.subsingleton_H_pi_FD (fun k => σ.d₀ k + d) hi hdF
      have hK : Subsingleton
          (GradedModule.H (GradedModule.Presentation.ker (σ.shiftP d)) (i + 1)) := by
        have := hdK d (le_of_max_le_right hd)
        exact (GradedModule.cohomologyMap_bijective_of_cochainMap_bijective (σ.kerToShift d)
          (GradedModule.Presentation.cochainMap_kerToShift_bijective σ d) (i + 1)).1.subsingleton
      exact GradedModule.Presentation.subsingleton_cohomology_of_shortExact (σ.shiftP d) i hF hK
  have hall : ∀ i, ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → 1 ≤ i →
      Subsingleton (GradedModule.H (GradedModule.shift M d) i) := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨d₀, h⟩ := main i hi M hM
      exact ⟨d₀, fun d hd _ => h d hd⟩
    · exact ⟨0, fun d _ h => absurd h hi⟩
  choose f hf using hall
  refine ⟨∑ i ∈ Finset.range (n + 1), |f i|, fun d hd i hi => ?_⟩
  by_cases hin : n < i
  · exact GradedModule.subsingleton_cohomology_of_lt (GradedModule.shift M d) hin
  · refine hf i d ?_ hi
    have h1 : |f i| ≤ ∑ j ∈ Finset.range (n + 1), |f j| :=
      Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 : f i ≤ |f i| := le_abs_self _
    linarith

end SerreVanishing

end ProjSpaceCech

theorem _root_.ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (M : ProjSpaceCech.GradedModule R n) (hM : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i → Subsingleton (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift M d) i) :=
  ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG' M hM

end
end S_ProjSpaceCech_GradedModule_subsingleton_cohomology_shift_of_isFG
end FermatProofs
end
