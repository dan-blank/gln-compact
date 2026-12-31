import ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsAlgebra
import ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.Coinduction
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch ArtinAllFields.Cx
open Sh.Face (LeviGroup IsStep IsProd lcoef low ends pair)
open ZetaCoefficients (CoinducedModule₃ evAt)
variable {p n n' N : ℕ} [Fact p.Prime] {K R R' B W W' Y J : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [CommRing B] [Algebra R B]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {X : Side p K} {S : Set (Pl K)}

section
variable {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} {π' : Submodule R' (GA K N → W')}

theorem coef_comp (w : W → W') (z : w 0 = 0) (h : ∀ f ∈ π, w ∘ f ∈ π') {f} (m : f ∈ coef S U π) : w ∘ f ∈ coef S U π' :=
  ⟨fun x => h _ (m.1 x), fun u h a => congrArg w (m.2.1 u h a), m.2.2.1.mono fun _ e a => congrArg w (e a),
    m.2.2.2.imp fun _ => .imp_right fun e a n => (congrArg w (e a n)).trans z⟩

variable (X S) {φ : R →+* R'} {w : W →ₛₗ[φ] W'} (h : ∀ f ∈ π, w ∘ f ∈ π')
include h

theorem isChange_sys (A) : IsChange w (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => coef_comp w w.map_zero h, fun _ _ m => mem_vanish.2 fun a k => (congrArg w (mem_vanish.1 m a k)).trans w.map_zero⟩

theorem isChange_rel (A₀ A) : IsChange w (X.rel (coef S (cong p K N) π) A₀ A) (X.rel (coef S (cong p K N) π') A₀ A) :=
  ⟨rfl, fun _ _ => rfl, fun s f m => ⟨coef_comp w w.map_zero h m.1, (isChange_sys X S h A₀).null s f m.2⟩, (isChange_sys X S h A).null⟩
end

theorem change_id (Ψ : OrdinaryCoefficientSystem N K R W) : change .id Ψ Ψ = .id := LinearMap.ext <|
  Sys.Ch.ind (fun _ _ => IsChange.of (w := .id) ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => id⟩) fun _ _ a b => by simp only [map_add, a, b]

def stab (π : Submodule R (Y → W)) : Subalgebra R (Module.End R W) where
  carrier := {t | ∀ f ∈ π, t ∘ f ∈ π}
  mul_mem' a b f m := a _ (b f m)
  add_mem' a b f m := π.add_mem (a f m) (b f m)
  algebraMap_mem' r _ m := π.smul_mem r m

structure Env (ℓ : B →ₗ[R] R) (T : Subalgebra R (Module.End R W)) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  φ : B →ₐ[R] A
  x : T → A
  Λ : A →ₗ[R] T
  aug : A → R
  Λ_x : ∀ t a, Λ (x t * a) = aug a • t
  aug_φ : ∀ b, aug (φ b) = ℓ b

attribute [instance] Env.ring Env.alg

theorem nonempty_env_of_subalgebra (ℓ : B →ₗ[R] R) (T : Subalgebra R (Module.End R W)) : Nonempty (Env ℓ T) :=
  ⟨TrivSqZeroExt B (T →₀ B), TrivSqZeroExt.inlAlgHom _ _ _, fun t => .inr (.single t 1),
    Finsupp.lsum R (fun t : T => ℓ.smulRight t) ∘ₗ (TrivSqZeroExt.sndHom B (T →₀ B)).restrictScalars R, fun a => ℓ a.fst, fun t a => by simp, fun _ => rfl⟩

namespace Env
variable {ℓ : B →ₗ[R] R} {T : Subalgebra R (Module.End R W)} (E : Env ℓ T)

def sub : Submodule E.A (CoinducedModule₃ R E.A W) where
  carrier := {F | ∀ t a, evAt (E.x t * a) F = t.1 (evAt (E.x 1 * a) F)}
  zero_mem' := by simp
  add_mem' f g t a := by simp only [map_add, f t a, g t a]
  smul_mem' c _ f t a := by simp only [ZetaCoefficients.evAt_smul, mul_assoc, f t]

def V : Type := E.sub
instance : AddCommGroup E.V := inferInstanceAs (AddCommGroup E.sub)
instance : Module E.A E.V := inferInstanceAs (Module E.A E.sub)

def val : E.V →ₗ[E.A] CoinducedModule₃ R E.A W := E.sub.subtype
def pr (a : E.A) : E.V →+ W := (evAt a).comp E.val.toAddMonoidHom

theorem coefficientProj_smul (a b : E.A) (v) : E.pr a (b • v) = E.pr (a * b) v := rfl
theorem pr_algebraMap_smul (a : E.A) (r : R) (v) : E.pr a (algebraMap R E.A r • v) = r • E.pr a v := ZetaCoefficients.evAt_alg r a (E.val v)
theorem pr_x_mul (t a v) : E.pr (E.x t * a) v = t.1 (E.pr (E.x 1 * a) v) := v.2 t a
theorem coefficientProj_ext {v w : E.V} (h : ∀ a, E.pr a v = E.pr a w) : v = w := Subtype.ext (CoinducedModule₃.ext h)

def up : W →ₛₗ[algebraMap R E.A] E.V where
  toFun w := ⟨(T.val.toLinearMap ∘ₗ E.Λ).flip w, fun t a => show (E.Λ _).1 w = t.1 ((E.Λ _).1 w) by simp [E.Λ_x]⟩
  map_add' v w := E.coefficientProj_ext fun a => (E.Λ a).1.map_add v w
  map_smul' r w := E.coefficientProj_ext fun a => ((E.Λ a).1.map_smul r w).trans (ZetaCoefficients.evAt_alg r a ((T.val.toLinearMap ∘ₗ E.Λ).flip w)).symm

theorem coefficientProj_inclusion (a w) : E.pr a (E.up w) = (E.Λ a).1 w := rfl

def lift (π : Submodule R (Y → W)) : Submodule E.A (Y → E.V) := (ZetaCoefficients.coSub E.A π).comap (E.val.compLeft Y)

theorem mem_lift {π : Submodule R (Y → W)} {F} : F ∈ E.lift π ↔ ∀ a, (fun y => E.pr a (F y)) ∈ π := .rfl

theorem up_mem {π : Submodule R (Y → W)} (le : T ≤ stab π) : ∀ f ∈ π, E.up ∘ f ∈ E.lift π := fun f m a => le (E.Λ a).2 f m

variable (X S) in
theorem good {π : Submodule R (GA K N → W)} (le : T ≤ stab π) :
    Good E.φ ℓ (E.x 1) E.x (change E.up (low X S π) (low X S (E.lift π))) fun t => change t.1 (low X S π) (low X S π) := by
  have L := ZetaCoefficients.isLift_sys E.A X S (cong p K N) π ∅
  have c := isChange_sys X S (w := E.val) (π := E.lift π) (π' := ZetaCoefficients.coSub E.A π) (fun _ => id) ∅
  have u := isChange_sys X S (E.up_mem le) ∅
  obtain ⟨D, hD, k⟩ : ∃ D : (low X S (E.lift π)).Ch →+ (low X S π).Ch, IsHom 0 D ∧
      ∀ (a : E.A) s F, F ∈ coef S (cong p K N) (E.lift π) → D (a • Sys.of _ s F) = Sys.of _ s (E.pr a ∘ F) := by
    refine ⟨(ZetaCoefficients.down _ _).comp (change E.val _ (low X S (ZetaCoefficients.coSub E.A π))).toAddMonoidHom, L.isHom_down.comp (c.isHom X.valid_sys X.valid_sys), fun a s F m => ?_⟩
    have m' : a • F ∈ (low X S (E.lift π)).sub s := Submodule.smul_mem _ a m
    rw [← ((low X S (E.lift π)).isCo_of.lin s).smul _ _ m, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, c.of m', L.down_of _ _ (c.sub _ _ m')]
    exact congrArg (fun a => (low X S π).of s (E.pr a ∘ F)) (one_mul a)
  have mem (a s) {F} (m : F ∈ coef S (cong p K N) (E.lift π)) : E.pr a ∘ F ∈ (low X S π).sub s := coef_comp _ (map_zero _) (fun _ h => E.mem_lift.1 h a) m
  refine ⟨X.valid_sys.isDifferentialGraded₂, X.valid_sys.isDifferentialGraded₂, D, hD, fun r y => ?_, fun t y => ?_, fun b y => ?_⟩ <;>
    refine Sys.Ch.ind (fun s F m => ?_) (fun _ _ a b => by simp only [map_add, smul_add, a, b]) y
  · rw [k _ s F m, ← one_smul E.A (Sys.of _ s F), k _ s F m, ← ((low X S π).isCo_of.lin s).smul _ _ (mem 1 s m)]
    exact congrArg _ (funext fun y => by simpa [coefficientProj_smul] using E.pr_algebraMap_smul 1 r (F y))
  · rw [k _ s F m, k _ s F m, (isChange_sys X S (le t.2) ∅).of (mem _ s m)]
    exact congrArg _ (funext fun y => by simpa using E.pr_x_mul t 1 (F y))
  · rw [u.of m, smul_smul, k _ s _ (u.sub s F m), ← ((low X S π).isCo_of.lin s).smul _ _ m]
    exact congrArg _ (funext fun y => by simp [coefficientProj_inclusion, E.Λ_x, E.aug_φ])

theorem lift_pair (π₁ : Submodule R (GA K n → W)) (π₂ : Submodule R (GA K n' → W)) : E.lift (pair π₁ π₂) = pair (E.lift π₁) (E.lift π₂) :=
  Submodule.ext fun _ => ⟨fun h => ⟨fun y a => (h a).1 y, fun y a => (h a).2 y⟩, fun h a => ⟨(h.1 · a), (h.2 · a)⟩⟩

variable [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ}

instance padic : Algebra ℤ_[p] E.A := ((algebraMap R E.A).comp (algebraMap _ R)).toAlgebra

theorem isStep {π} {σ : Submodule R (LeviGroup n n' (Af K) → W)} (h : IsStep X S π σ) : IsStep X S (E.lift π) (E.lift σ) := by
  have mono {π π' : Submodule R (GA K (n + n') → W)} (le : coef S (cong p K _) π ≤ coef S (cong p K _) π') :
      coef S (cong p K _) (E.lift π) ≤ coef S (cong p K _) (E.lift π') :=
    fun F m => ⟨fun x a => (le (coef_comp (E.pr a) (map_zero _) (fun _ h => E.mem_lift.1 h a) m)).1 x, m.2⟩
  have wt (F : LeviGroup n n' (Af K) → E.V) : (fun m => Sh.Face.cellWt E.A X S false m • F m) ∈ E.lift σ ↔ ∀ a, (fun m => Sh.Face.cellWt R X S false m • E.pr a (F m)) ∈ σ := by
    simp only [← E.pr_algebraMap_smul]; rfl
  refine ⟨h.lev, by simpa using h.nil.map (algebraMap R E.A), h.pos, h.pos', ((mono h.eq.le).antisymm (mono h.eq.ge)).trans (congrArg _ (Submodule.ext fun F => ?_))⟩
  exact ⟨fun k y => ⟨fun w => E.coefficientProj_ext fun a => (k a y).1 w, (wt _).2 fun a => (k a y).2⟩, fun k a y => ⟨fun w => congrArg (E.pr a) ((k y).1 w), (wt _).1 (k y).2 a⟩⟩

variable (δ) in
def chr (i : Fin N) : (Af K)ˣ →* E.Aˣ := (Units.map (algebraMap R E.A).toMonoidHom).comp (δ i)

theorem isChar (c : IsChar p S δ) : IsChar p S (E.chr δ) :=
  ⟨c.lev, by simpa using c.nil.map (algebraMap R E.A), fun i => (c.smooth i).comp (Units.map (algebraMap R E.A).toMonoidHom)⟩

theorem wt_chr (t) : (X.wt S (E.chr δ) t : E.A) = algebraMap R E.A (X.wt S δ t) := by
  refine congrArg Units.val (?_ : _ = Units.map (algebraMap R E.A).toMonoidHom (X.wt S δ t))
  simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, map_inv, map_mul, map_pow]
  rfl

theorem lift_flaggedFunctions_eq : E.lift (X.principalSeriesAt W S δ) = X.principalSeriesAt E.V S (E.chr δ) := Submodule.ext fun F =>
  ⟨fun h b t k y => E.coefficientProj_ext fun a => by rw [wt_chr, pr_algebraMap_smul]; exact h a b t k y,
    fun h a b t k y => (congrArg (E.pr a) (h b t k y)).trans (by rw [wt_chr, pr_algebraMap_smul]; rfl)⟩

variable (X S δ) in
theorem alg_mem : ∀ f ∈ X.principalSeriesAt R S δ, (algebraMap R E.A).toSemilinearMap ∘ f ∈ X.principalSeriesAt E.A S (E.chr δ) := fun f m b t k y => by
  rw [wt_chr]; simp [m b t k y]

variable (X) in
theorem isExt (c : IsChar p S δ) : IsExt (change (algebraMap R E.A).toSemilinearMap (low X S (X.principalSeriesAt R S δ)) (low X S (X.principalSeriesAt E.A S (E.chr δ)))) := by
  have k := isChange_sys X S (E.alg_mem X S δ) ∅
  obtain ⟨F, e⟩ := X.exists_baseChange (A := ∅) (δ' := E.chr δ) c (fun _ h => h.elim) fun _ _ => rfl
  refine ⟨X.valid_sys.isDifferentialGraded₂, X.valid_sys.isDifferentialGraded₂, k.isHom X.valid_sys X.valid_sys, F, fun y => ?_⟩
  exact Sys.Ch.ind (fun s f m => (e s f m).trans (k.of m).symm) (fun _ _ a b => by rw [TensorProduct.tmul_add, map_add, map_add, a, b]) y

end Env

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

variable (n n' R X S) in
structure Pack where
  {W W₁ W₂ : Type}
  [g : AddCommGroup W] [m : Module R W] [g₁ : AddCommGroup W₁] [m₁ : Module R W₁] [g₂ : AddCommGroup W₂] [m₂ : Module R W₂]
  {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)} {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}
  step : IsStep X S π σ
  prod : IsProd p S σ μ π₁ π₂

namespace Pack
attribute [instance] g m g₁ m₁ g₂ m₂
variable (φ : R →+* R') (P : Pack n n' R X S) (P' : Pack n n' R' X S) (b : Bool)

structure Hom where
  w : P.W →ₛₗ[φ] P'.W
  w₁ : P.W₁ →ₛₗ[φ] P'.W₁
  w₂ : P.W₂ →ₛₗ[φ] P'.W₂
  hμ : ∀ x y, w (P.μ x y) = P'.μ (w₁ x) (w₂ y)
  h : ∀ f ∈ P.π, w ∘ f ∈ P'.π
  h₁ : ∀ f ∈ P.π₁, w₁ ∘ f ∈ P'.π₁
  h₂ : ∀ f ∈ P.π₂, w₂ ∘ f ∈ P'.π₂

namespace Hom
variable {φ P P'} (u : Hom φ P P')

abbrev src := change u.w (ends X S P.π {b}) (ends X S P'.π {b})
abbrev tgt := TensorProduct.map (change u.w₁ (low X S P.π₁) (low X S P'.π₁)) (change u.w₂ (low X S P.π₂) (low X S P'.π₂))

end Hom

variable (𝒯 : Set (Hom (.id R) P P))

def EndHtpy (e : ℤ) (Y Z : (ends X S P.π {b}).Ch →ₗ[R] (low X S P.π₁).Ch ⊗[R] (low X S P.π₂).Ch) : Prop :=
  ∃ H : (ends X S P.π {b}).Ch →ₗ[R] (low X S P.π₁).Ch ⊗[R] (low X S P.π₂).Ch, Deg (e + 1) H ∧ (∀ y, Y y - Z y = d (H y) + H (d y)) ∧
    ∀ t ∈ 𝒯, ∀ y, H (t.src b y) = t.tgt (H y)

def Natural : Prop := ∀ (B : Type) [CommRing B] [Algebra R B] (ℓ : B →ₗ[R] R), ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra ℤ_[p] A)
  (φ : B →ₐ[R] A) (P' : Pack n n' A X S) (u : Hom (algebraMap R A) P P'),
    (∀ z (r : R), (∀ f ∈ lcoef p S P.σ, ∀ a, f (a * z) = r • f a) → ∀ f ∈ lcoef p S P'.σ, ∀ a, f (a * z) = algebraMap R A r • f a) ∧
    ∀ b {e Y Z Y' Z'}, Lifts φ (u.src b) u.tgt Y Y' → Lifts φ (u.src b) u.tgt Z Z' → Htpy A e Y' Z' → P.EndHtpy b 𝒯 e (Y ℓ) (Z ℓ)

end Pack

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
