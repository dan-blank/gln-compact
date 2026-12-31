import ForMathlib.NumberTheory.Buildings.Defs
import ForMathlib.NumberTheory.SphericalFunctions.Defs
import ForMathlib.NumberTheory.SplitGroups.Roots.Defs

open scoped Pointwise commutatorElement

noncomputable section

namespace Science.SplitGroups

section Tits

variable {G W S : Type*} [Group G] [Group W]

def parabolic (B N : Subgroup G) (π : N →* W) (s : S → W) (J : Set S) : Subgroup G :=
  B ⊔ ((Subgroup.closure (s '' J)).comap π).map N.subtype

end Tits

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

def ExtendedWeyl : Type _ :=
  Multiplicative Y ⋊[(MulAutMultiplicative Y).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut P.flip.weylGroup Y)] P.flip.weylGroup

def Apartment (_ : RootDatum ι X Y) : Type _ := X →ₗ[ℤ] ℝ

namespace Apartment

instance instAddCommGroup : AddCommGroup (Apartment P) := inferInstanceAs (AddCommGroup (X →ₗ[ℤ] ℝ))
instance : Module ℝ (Apartment P) := inferInstanceAs (Module ℝ (X →ₗ[ℤ] ℝ))
instance : FunLike (Apartment P) X ℝ := inferInstanceAs (FunLike (X →ₗ[ℤ] ℝ) X ℝ)
instance : LinearMapClass (Apartment P) ℤ X ℝ := inferInstanceAs (LinearMapClass (X →ₗ[ℤ] ℝ) ℤ X ℝ)

variable {P}

def eval (x : Apartment P) (α : ι × ℤ) : ℝ := x (P.root α.1) + α.2

variable (P) in
def ofCoweight (y : Y) : Apartment P :=
  (Int.castAddHom ℝ).toIntLinearMap ∘ₗ P.toLinearMap.flip y

end Apartment

namespace ExtendedWeyl

instance instGroup : Group (ExtendedWeyl P) := inferInstanceAs (Group (_ ⋊[_] _))

variable {P}

def linear : ExtendedWeyl P →* P.flip.weylGroup := SemidirectProduct.rightHom

def shift (w : ExtendedWeyl P) : Y := w.left.toAdd

variable (P) in
def reflection (α : ι × ℤ) : ExtendedWeyl P :=
  ⟨.ofAdd (-α.2 • P.coroot α.1), RootPairing.weylGroup.ofIdx P.flip α.1⟩

instance : MulAction (ExtendedWeyl P) (Apartment P) where
  smul w x := (show Apartment P from x ∘ₗ (linear w).1.coweightMap) +
    Apartment.ofCoweight P w.shift
  one_smul x := LinearMap.ext fun χ => by
    change x χ + ((P.toLinearMap χ 0 : ℤ) : ℝ) = x χ
    simp
  mul_smul v w x := LinearMap.ext fun χ => by
    change x ((linear w).1.coweightMap ((linear v).1.coweightMap χ)) +
      ((P.toLinearMap χ (v.shift + linear v • w.shift) : ℤ) : ℝ) =
      x ((linear w).1.coweightMap ((linear v).1.coweightMap χ)) +
      ((P.toLinearMap ((linear v).1.coweightMap χ) w.shift : ℤ) : ℝ) +
      ((P.toLinearMap χ v.shift : ℤ) : ℝ)
    rw [map_add, Subgroup.smul_def, aut_pairing_smul, Int.cast_add]
    ring

instance : MulAction (ExtendedWeyl P) (ι × ℤ) where
  smul w α := ((linear w).1 • α.1, α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift)
  one_smul α := Prod.ext rfl <| by
    change α.2 - P.toLinearMap _ 0 = _
    simp
  mul_smul v w α := Prod.ext rfl <| by
    change α.2 - P.toLinearMap (P.root ((linear v).1 • (linear w).1 • α.1))
      (v.shift + linear v • w.shift) = α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift -
      P.toLinearMap (P.root ((linear v).1 • (linear w).1 • α.1)) v.shift
    rw [map_add, Subgroup.smul_def, aut_pairing_smul, aut_coweightMap_root]
    ring

theorem eval_smul (w : ExtendedWeyl P) (x : Apartment P) (α : ι × ℤ) :
    (w • x).eval (w • α) = x.eval α := by
  change x ((linear w).1.coweightMap (P.root ((linear w).1 • α.1))) +
    ((P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift : ℤ) : ℝ) +
    ((α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift : ℤ) : ℝ) = x (P.root α.1) + α.2
  rw [aut_coweightMap_root, Int.cast_sub]
  ring

end ExtendedWeyl

def affineWeyl : Subgroup (ExtendedWeyl P) := Subgroup.closure (Set.range (ExtendedWeyl.reflection P))

variable {P} (b : P.Base)

def IsPosAffine (α : ι × ℤ) : Prop := 0 < α.2 ∨ α.2 = 0 ∧ b.IsPos α.1

def SimpleAffine : Type _ :=
  {α : ι × ℤ // IsPosAffine b α ∧
    ∀ β, IsPosAffine b β → β ≠ α → IsPosAffine b (ExtendedWeyl.reflection P α • β)}

def SimpleAffine.reflection (α : SimpleAffine b) : affineWeyl P :=
  ⟨.reflection P α.1, Subgroup.subset_closure ⟨_, rfl⟩⟩

section Hecke

variable (C : Type*) [Field C] {G : Type*} [Group G] (H : Subgroup G)

abbrev HeckeAlgebra : Type _ :=
  (Representation.ofMulAction C G (G ⧸ H)).IntertwiningMap (Representation.ofMulAction C G (G ⧸ H))

variable {C H} in
def HeckeAlgebra.coeff (T : HeckeAlgebra C H) : G ⧸ H →₀ C :=
  (T (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1)).coeff

def mean {A : Type*} [CommRing A] [Algebra C A] (φ : G → A) (g : G) : A :=
  (Nat.card (MulAction.orbit H (g : G ⧸ H)) : C)⁻¹ • SphericalFunctions.heckeOperator H g φ 1

end Hecke

def HasConductor (R : Type*) {K C : Type*} [CommRing R] [Field K] [Algebra R K] [Monoid C]
    (ψ : AddChar K C) : Prop :=
  ∀ x : K, (∀ a : R, ψ (algebraMap R K a * x) = 1) ↔ x ∈ (algebraMap R K).range

structure ValuedRootDatum (G : Type*) [Group G] where
  U : ι × ℤ → Subgroup G
  N : Subgroup G
  ν : N →* ExtendedWeyl P
  surjective : Function.Surjective ν
  succ_lt (a : ι) (k : ℤ) : U (a, k + 1) < U (a, k)
  iInf_eq_bot (a : ι) : ⨅ k, U (a, k) = ⊥
  conj_mem (n : N) (α : ι × ℤ) : ∀ u ∈ U α, (n * u * n⁻¹ : G) ∈ U (ν n • α)
  commutator_le (α β : ι × ℤ) : P.root α.1 ≠ -P.root β.1 → ⁅U α, U β⁆ ≤
    ⨆ (γ : ι × ℤ) (_ : ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
      r • P.root γ.1 = p • P.root α.1 + q • P.root β.1 ∧ p * α.2 + q * β.2 ≤ r * γ.2), U γ
  exists_reflection (a : ι) (k : ℤ) : ∀ u ∈ U (a, k), u ∉ U (a, k + 1) →
    ∃ v ∈ U (P.reflectionPerm a a, -k), ∃ v' ∈ U (P.reflectionPerm a a, -k), ∃ m : N,
      (m : G) = v * u * v' ∧ ν m = .reflection P (a, k)
  eq_one (t : N) : ExtendedWeyl.linear (ν t) = 1 → ∀ u ∈ ⨆ (α : ι × ℤ) (_ : b.IsPos α.1), U α,
    (t * u : G) ∈ ⨆ (α : ι × ℤ) (_ : ¬b.IsPos α.1), U α → (t * u : G) = 1
  sup_eq_top : N ⊔ ⨆ α, U α = ⊤

namespace ValuedRootDatum

variable {b} {G : Type*} [Group G] (D : ValuedRootDatum b G)

def unipotent : Subgroup G := ⨆ (α : ι × ℤ) (_ : b.IsPos α.1), D.U α

def compactTorus : Subgroup G := D.ν.ker.map D.N.subtype

def parahoric (x : Apartment P) : Subgroup G :=
  D.compactTorus ⊔ ⨆ (α : ι × ℤ) (_ : 0 ≤ x.eval α), D.U α

def hyperspecial : Subgroup G := D.parahoric 0

def fixer (Ω : Set (Apartment P)) : Subgroup G :=
  ((fixingSubgroup (ExtendedWeyl P) Ω).comap D.ν).map D.N.subtype ⊔
    ⨆ (α : ι × ℤ) (_ : ∀ x ∈ Ω, 0 ≤ x.eval α), D.U α

theorem conj_mem_fixer (n : D.N) {Ω : Set (Apartment P)} {g : G} (hg : g ∈ D.fixer Ω) :
    (n * g * n⁻¹ : G) ∈ D.fixer (D.ν n • Ω) := by
  change g ∈ (D.fixer (D.ν n • Ω)).comap (MulAut.conj (n : G)).toMonoidHom
  refine (sup_le ?_ (iSup₂_le fun α hα u hu => ?_) : D.fixer Ω ≤ _) hg
  · rintro _ ⟨m, hm, rfl⟩
    refine Subgroup.mem_sup_left ⟨n * m * n⁻¹, (mem_fixingSubgroup_iff _).2 ?_, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [map_mul, map_inv, mul_smul, inv_smul_smul]
    rw [(mem_fixingSubgroup_iff _).1 hm x hx]
  · refine Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem (D.ν n • α)
      (Subgroup.mem_iSup_of_mem ?_ (D.conj_mem n α u hu)))
    rintro _ ⟨x, hx, rfl⟩
    exact (ExtendedWeyl.eval_smul _ x α).symm ▸ hα x hx

def buildingSetoid : Setoid (G × Apartment P) where
  r p q := ∃ n : D.N, q.2 = D.ν n • p.2 ∧ p.1⁻¹ * q.1 * n ∈ D.fixer {p.2}
  iseqv :=
    { refl p := ⟨1, by simp, by simp⟩
      symm := fun ⟨n, e, h⟩ => ⟨n⁻¹, by simp [e], by
        simpa [e, mul_assoc] using D.conj_mem_fixer n (inv_mem h)⟩
      trans := fun ⟨n, e, h⟩ ⟨m, e', h'⟩ => ⟨m * n, by simp [e, e', mul_smul], by
        have := D.conj_mem_fixer n⁻¹ h'
        rw [Set.smul_set_singleton, e, map_inv, inv_smul_smul] at this
        simpa [mul_assoc] using mul_mem h this⟩ }

def Building : Type _ := Quotient D.buildingSetoid

instance : MulAction G D.Building where
  smul g := Quotient.map' (fun p => (g * p.1, p.2)) fun _ _ ⟨n, e, h⟩ =>
    ⟨n, e, by simpa [mul_assoc] using h⟩
  one_smul p := Quotient.inductionOn' p fun p => congrArg Quotient.mk'' (by simp)
  mul_smul g h p := Quotient.inductionOn' p fun p => congrArg Quotient.mk'' (by simp [mul_assoc])

open SphericalFunctions (heckeOperator)

variable {C : Type*} [Field C]

variable {A : Type*} [CommRing A] [Algebra C A]

def IsWhittaker (ψ : D.unipotent →* C) (W : G → A) : Prop :=
  ∀ (u : D.unipotent), ∀ k ∈ D.hyperspecial, ∀ g, W (u * g * k) = ψ u • W g

variable [Fintype ι] (rt : ℕ → C)

end ValuedRootDatum

end Science.SplitGroups
