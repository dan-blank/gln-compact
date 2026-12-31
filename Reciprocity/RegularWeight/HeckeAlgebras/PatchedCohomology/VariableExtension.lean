import Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import ForMathlib.Compatibility.MemLp
import Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight Classicality CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.InducedCoefficientMaps
section ind
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) {M M' : FiniteCoefficientModule A P.Δ}
def inducedPointwiseMap₃ (ψ : FX P F M →+ FX P F M') (h : ∀ δ v, ψ (fm F (M.act δ) v) = fm F (M'.act δ) (ψ v)) :
    IndS P F M →+ IndS P F M' where
  toFun f := ⟨fun g => ψ (f.1 g), fun k hk g => by
    show fm F (M'.act ⟨k, P.le k hk⟩) (ψ (f.1 (g * k))) = ψ (f.1 g)
    rw [← h, f.2 k hk g]⟩
  map_zero' := Subtype.ext (funext fun g => map_zero ψ)
  map_add' f f' := Subtype.ext (funext fun g => map_add ψ _ _)
theorem inducedPointwiseMap_indU (ψ : FX P F M →+ FX P F M') h (a : σ) (f : IndS P F M) :
    inducedPointwiseMap₃ P F ψ h (indU P F M a f) = indU P F M' a (inducedPointwiseMap₃ P F ψ h f) := Subtype.ext (funext fun g => by
  show ψ (∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep a, fm F (M'.act x) (ψ (f.1 (g * x)))
  rw [map_sum]; exact Finset.sum_congr rfl fun x _ => h _ _)
theorem inducedPointwiseMap_indG (ψ : FX P F M →+ FX P F M') h (hr : ∀ γ v, ψ ((F.obj (ModuleCat.of A M.X)).ρ γ v) = (F.obj (ModuleCat.of A M'.X)).ρ γ (ψ v))
    (γ : Γ) (f : IndS P F M) : inducedPointwiseMap₃ P F ψ h (inducedLeftTranslation P F M γ f) = inducedLeftTranslation P F M' γ (inducedPointwiseMap₃ P F ψ h f) :=
  Subtype.ext (funext fun g => hr _ _)
theorem inducedPointwiseMap_smul (ψ : FX P F M →+ FX P F M') h (r : R) (hr : ∀ v, ψ (r • v) = r • ψ v) (f : IndS P F M) :
    inducedPointwiseMap₃ P F ψ h (r • f) = r • inducedPointwiseMap₃ P F ψ h f := Subtype.ext (funext fun g => hr _)
theorem indA_C (r : R) (f : IndS P F M) : indA P F M (MvPolynomial.C r) f = r • f := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
end ind
section coch
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N N' : Rep.{0} T Γ}
def cochainPointwiseMap (u : N.V →+ N'.V) (hu : ∀ γ v, u (N.ρ γ v) = N'.ρ γ (u v)) (j : ℕ) : IntegralDuality.coch 𝒜 ℬ N j →+ IntegralDuality.coch 𝒜 ℬ N' j where
  toFun f := ⟨fun y => u (f.1 y), fun γ y => by simp only; rw [f.2.1, hu], fun y h => by simp only; rw [f.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero u)
  map_add' f f' := Subtype.ext (funext fun y => map_add u _ _)
theorem cochainPointwiseMap_val (u : N.V →+ N'.V) hu j (f : IntegralDuality.coch 𝒜 ℬ N j) y : (cochainPointwiseMap 𝒜 ℬ u hu j f).1 y = u (f.1 y) := rfl
theorem differential_cochainPointwiseMap (u : N.V →+ N'.V) hu j (f : IntegralDuality.coch 𝒜 ℬ N j) :
    IntegralDuality.dCo 𝒜 ℬ N' j (cochainPointwiseMap 𝒜 ℬ u hu j f) = cochainPointwiseMap 𝒜 ℬ u hu (j + 1) (IntegralDuality.dCo 𝒜 ℬ N j f) := Subtype.ext (funext fun y => by
  rw [cochainPointwiseMap_val, IntegralDuality.dCo_val, IntegralDuality.dCo_val]
  split_ifs
  · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]; rfl
  · simp)
theorem cochainPointwiseMap_smul (u : N.V →+ N'.V) hu j (c : T) (hc : ∀ v, u (c • v) = c • u v) (f : IntegralDuality.coch 𝒜 ℬ N j) :
    cochainPointwiseMap 𝒜 ℬ u hu j (c • f) = c • cochainPointwiseMap 𝒜 ℬ u hu j f := Subtype.ext (funext fun y => hc _)
end coch
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
theorem exists_eq_add_mul_of_splitting {σ : Type} (R₀ : ∀ n, Subring (R n)) (Y : ∀ n, R n) (h : Spl (subringCoeffPolynomials σ R₀) (fun n => MvPolynomial.C (Y n)))
    (n : ℕ) (r : R n) : ∃ r₀ ∈ R₀ n, ∃ r₁, r = r₀ + Y n * r₁ := by
  classical
  obtain ⟨b₀, b₁, hb₀, hb⟩ := h (Pi.single n (MvPolynomial.C r))
  have e := congrArg (MvPolynomial.coeff 0) (congrFun hb n)
  obtain ⟨p, hp⟩ := hb₀ n
  refine ⟨MvPolynomial.coeff 0 (b₀ n), ?_, MvPolynomial.coeff 0 (b₁ n), ?_⟩
  · rw [← hp, CompatibilityTheory.MvPolynomial.coeff_map]; exact (MvPolynomial.coeff 0 p).2
  · simpa [CompatibilityTheory.MvPolynomial.coeff_C_mul] using e
theorem mem_subring_of_splitting_of_nilpotent {σ : Type} (R₀ : ∀ n, Subring (R n)) (Y : ∀ n, R n) (h : Spl (subringCoeffPolynomials σ R₀) (fun n => MvPolynomial.C (Y n)))
    (n K : ℕ) (hK : Y n ^ K = 0) (S : Subring (R n)) (h0 : R₀ n ≤ S) (hy : Y n ∈ S) (r : R n) : r ∈ S := by
  have key : ∀ k (r : R n), ∃ s ∈ S, ∃ t, r = s + Y n ^ k * t := by
    intro k
    induction k with
    | zero => exact fun r => ⟨0, S.zero_mem, r, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨s, hs, t, rfl⟩ := ih r
      obtain ⟨t₀, ht₀, t₁, rfl⟩ := exists_eq_add_mul_of_splitting R₀ Y h n t
      exact ⟨s + Y n ^ k * t₀, S.add_mem hs (S.mul_mem (S.pow_mem hy k) (h0 ht₀)), t₁, by ring⟩
  obtain ⟨s, hs, t, rfl⟩ := key K r
  rwa [hK, zero_mul, add_zero]
theorem adjoin_variables_eq_top {σ H : Type} [CommRing H] (R₀ : ∀ n, Subring (R n)) (Y : ∀ n, R n) (h : Spl (subringCoeffPolynomials σ R₀) (fun n => MvPolynomial.C (Y n)))
    (n K : ℕ) (hK : Y n ^ K = 0) (φ : MvPolynomial σ (R n) ≃+* H) :
    Algebra.adjoin ((R₀ n).map (φ.toRingHom.comp MvPolynomial.C)) (insert (φ (MvPolynomial.C (Y n)))
      (Set.range fun t => φ (MvPolynomial.X t))) = ⊤ := by
  set B := (R₀ n).map (φ.toRingHom.comp MvPolynomial.C)
  set Ad := Algebra.adjoin B (insert (φ (MvPolynomial.C (Y n))) (Set.range fun t => φ (MvPolynomial.X t)))
  have hC : ∀ r, φ (MvPolynomial.C r) ∈ Ad := by
    intro r
    refine mem_subring_of_splitting_of_nilpotent R₀ Y h n K hK (Ad.toSubring.comap (φ.toRingHom.comp MvPolynomial.C)) ?_ ?_ r
    · intro r₀ hr₀
      have : φ (MvPolynomial.C r₀) ∈ B := ⟨r₀, hr₀, rfl⟩
      exact Ad.algebraMap_mem (⟨_, this⟩ : B)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← φ.apply_symm_apply x]
  induction φ.symm x using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => rw [map_add]; exact Ad.add_mem hp hq
  | mul_X p t hp => rw [map_mul]; exact Ad.mul_mem hp (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨t, rfl⟩))
end IntegralDuality.InducedCoefficientMaps
end
end
section

open ChangeOfWeight Classicality CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.LevelKilledModules
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R}
  {A₀ : Subring A} {R₀ : ∀ n, Subring (R n)}
  {φ : ∀ n (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → (((𝒳.F n).obj X).V →+ ((𝒳.F n).obj Y).V)}
abbrev IsKilledByLevel (n : ℕ) (X : Type) [AddCommGroup X] [Module A X] : Prop := (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A X) = ⊥
section ph
variable (hP : PNat 𝒳 A₀ R₀ φ) (n : ℕ)
variable {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
include hP
theorem phi_lin (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) (g : X →ₗ[A] Y) v :
    φ n (ModuleCat.of A X) (ModuleCat.of A Y) (g.restrictScalars A₀) v = fm (𝒳.F n) g v :=
  ((hP.all n _ _ (ModuleCat.of A X) hX hY hX).1 (ModuleCat.ofHom g) v)
theorem coeffMap_add_of_killed (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) (f g : ModuleCat.of A X →ₗ[A₀] ModuleCat.of A Y) v :
    φ n _ _ (f + g) v = φ n _ _ f v + φ n _ _ g v := (hP.all n _ _ (ModuleCat.of A X) hX hY hX).2.1 f g v
theorem coeffMap_comp_of_killed (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) (hZ : IsKilledByLevel (𝒳 := 𝒳) n Z) (f : ModuleCat.of A X →ₗ[A₀] ModuleCat.of A Y)
    (g : ModuleCat.of A Y →ₗ[A₀] ModuleCat.of A Z) v :
    φ n (ModuleCat.of A X) (ModuleCat.of A Z) (g ∘ₗ f) v = φ n _ _ g (φ n _ _ f v) := (hP.all n _ _ _ hX hY hZ).2.2.1 f g v
theorem coeffMap_zero_of_killed (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) v :
    φ n (ModuleCat.of A X) (ModuleCat.of A Y) 0 v = 0 := by
  have := coeffMap_add_of_killed hP n hX hY 0 0 v
  rw [add_zero] at this
  simpa using this
theorem coeffMap_sum_of_killed (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) {ι : Type} (s : Finset ι)
    (f : ι → (ModuleCat.of A X →ₗ[A₀] ModuleCat.of A Y)) v : φ n _ _ (∑ i ∈ s, f i) v = ∑ i ∈ s, φ n _ _ (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffMap_zero_of_killed hP n hX hY v
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeffMap_add_of_killed hP n hX hY, ih]
theorem phRho (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) (f : ModuleCat.of A X →ₗ[A₀] ModuleCat.of A Y) γ v :
    φ n _ _ f (((𝒳.F n).obj (ModuleCat.of A X)).ρ γ v) = ((𝒳.F n).obj (ModuleCat.of A Y)).ρ γ (φ n _ _ f v) :=
  (hP.all n _ _ (ModuleCat.of A X) hX hY hX).2.2.2.1 f γ v
theorem phi_R (hX : IsKilledByLevel (𝒳 := 𝒳) n X) (hY : IsKilledByLevel (𝒳 := 𝒳) n Y) (f : ModuleCat.of A X →ₗ[A₀] ModuleCat.of A Y) (r : R n) (hr : r ∈ R₀ n) v :
    φ n _ _ f (r • v) = r • φ n _ _ f v := (hP.all n _ _ (ModuleCat.of A X) hX hY hX).2.2.2.2 f r hr v
end ph
section coord
variable {Δ : Type} [Monoid Δ] (a b : FiniteCoefficientModule A Δ) {k : ℕ} (e : b.X ≃+ (Fin k → a.X))
  (hA₀ : ∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i)
def summandInclusion (i : Fin k) : ModuleCat.of A a.X →ₗ[A₀] ModuleCat.of A b.X where
  toFun v := e.symm (Pi.single i v)
  map_add' v w := by rw [← map_add, Pi.single_add]
  map_smul' c v := by
    apply e.injective
    show e (e.symm (Pi.single i ((c : A) • v))) = e ((c : A) • e.symm (Pi.single i v))
    rw [hA₀ _ c.2, e.apply_symm_apply, e.apply_symm_apply]
    funext l; by_cases h : l = i
    · subst h; simp
    · simp [h]
def summandProjection₂ (i : Fin k) : ModuleCat.of A b.X →ₗ[A₀] ModuleCat.of A a.X where
  toFun v := e v i
  map_add' v w := by simp
  map_smul' c v := by
    show e ((c : A) • v) i = (c : A) • e v i
    rw [hA₀ _ c.2]
theorem prj_inc (i j : Fin k) : summandProjection₂ a b e hA₀ j ∘ₗ summandInclusion a b e hA₀ i =
    if i = j then (LinearMap.id : a.X →ₗ[A] a.X).restrictScalars A₀ else 0 := by
  ext v
  show e (e.symm (Pi.single i v)) j = _
  rw [e.apply_symm_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; simp [Ne.symm h]
theorem sumιπ : ∑ i, summandInclusion a b e hA₀ i ∘ₗ summandProjection₂ a b e hA₀ i = (LinearMap.id : b.X →ₗ[A] b.X).restrictScalars A₀ := by
  ext w
  apply e.injective
  rw [LinearMap.sum_apply]
  show e (∑ i, e.symm (Pi.single i (e w i))) = e w
  rw [← map_sum, e.apply_symm_apply, Finset.univ_sum_single]
variable (he : ∀ δ v, e (b.act δ v) = fun i => a.act δ (e v i))
include he in
theorem actι (i : Fin k) (δ : Δ) : summandInclusion a b e hA₀ i ∘ₗ (a.act δ).restrictScalars A₀ = (b.act δ).restrictScalars A₀ ∘ₗ summandInclusion a b e hA₀ i := by
  ext v
  apply e.injective
  show e (e.symm (Pi.single i (a.act δ v))) = e (b.act δ (e.symm (Pi.single i v)))
  rw [he, e.apply_symm_apply, e.apply_symm_apply]
  funext l; by_cases h : l = i
  · subst h; simp
  · simp [h]
include he in
theorem actπ (i : Fin k) (δ : Δ) : summandProjection₂ a b e hA₀ i ∘ₗ (b.act δ).restrictScalars A₀ = (a.act δ).restrictScalars A₀ ∘ₗ summandProjection₂ a b e hA₀ i := by
  ext v
  show e (b.act δ v) i = a.act δ (e v i)
  rw [he]
theorem shift_prj (y : A) (hy : ∀ v i, e (y • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) (j : Fin k) :
    summandProjection₂ a b e hA₀ j ∘ₗ ((y • LinearMap.id : b.X →ₗ[A] b.X).restrictScalars A₀) =
      if h : (j : ℕ) = 0 then 0 else summandProjection₂ a b e hA₀ ⟨j - 1, by omega⟩ := by
  ext v
  show e (y • v) j = _
  rw [hy]
  by_cases h : (j : ℕ) = 0
  · simp [h]
  · simp [h]; rfl
end coord
end IntegralDuality.LevelKilledModules
end
end
section

open ChangeOfWeight Classicality CategoryTheory IntegralDuality.InducedCoefficientMaps IntegralDuality.LevelKilledModules

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.PatchedVariableExtension
section values
variable {A Γ 𝒢 Tp Δ : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {𝒳 : PrimeToPFunctor A Γ U R} {A₀ : Subring A} {R₀ : ∀ n, Subring (R n)}
  (φ : ∀ n (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → (((𝒳.F n).obj X).V →+ ((𝒳.F n).obj Y).V)) (hP : PNat 𝒳 A₀ R₀ φ) (n : ℕ)
  (P : HeckeMonoidDatum Γ 𝒢 Tp) (ee : P.Δ →* Δ) (a b : FiniteCoefficientModule A Δ) {k : ℕ} (e : b.X ≃+ (Fin k → a.X))
  (hA₀ : ∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) (he : ∀ δ v, e (b.act δ v) = fun i => a.act δ (e v i))
  (ha : IsKilledByLevel (𝒳 := 𝒳) n a.X) (hb : IsKilledByLevel (𝒳 := 𝒳) n b.X)
theorem functorMap_id_apply₃ {R : Type} [CommRing R] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (X : Type) [AddCommGroup X] [Module A X] v :
    fm F (LinearMap.id : X →ₗ[A] X) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl
def valueInclusion (i : Fin k) : FX P (𝒳.F n) (restrictFiniteModule₂ ee a) →+ FX P (𝒳.F n) (restrictFiniteModule₂ ee b) := φ n _ _ (summandInclusion a b e hA₀ i)
def valueProjection (i : Fin k) : FX P (𝒳.F n) (restrictFiniteModule₂ ee b) →+ FX P (𝒳.F n) (restrictFiniteModule₂ ee a) := φ n _ _ (summandProjection₂ a b e hA₀ i)
include hP ha hb he
theorem valueInclusion_act (i : Fin k) δ v : valueInclusion φ n P ee a b e hA₀ i (fm (𝒳.F n) ((restrictFiniteModule₂ ee a).act δ) v) =
    fm (𝒳.F n) ((restrictFiniteModule₂ ee b).act δ) (valueInclusion φ n P ee a b e hA₀ i v) := by
  suffices H : ∀ v : ((𝒳.F n).obj (ModuleCat.of A a.X)).V, φ n _ _ (summandInclusion a b e hA₀ i) (fm (𝒳.F n) (a.act (ee δ)) v) =
    fm (𝒳.F n) (b.act (ee δ)) (φ n _ _ (summandInclusion a b e hA₀ i) v) from H v
  intro v
  have h := coeffMap_comp_of_killed hP n ha ha hb ((a.act (ee δ)).restrictScalars A₀) (summandInclusion a b e hA₀ i) v
  rw [actι a b e hA₀ he, coeffMap_comp_of_killed hP n ha hb hb, phi_lin hP n ha ha, phi_lin hP n hb hb] at h
  exact h.symm
theorem valueProjection_act (i : Fin k) δ v : valueProjection φ n P ee a b e hA₀ i (fm (𝒳.F n) ((restrictFiniteModule₂ ee b).act δ) v) =
    fm (𝒳.F n) ((restrictFiniteModule₂ ee a).act δ) (valueProjection φ n P ee a b e hA₀ i v) := by
  suffices H : ∀ v : ((𝒳.F n).obj (ModuleCat.of A b.X)).V, φ n _ _ (summandProjection₂ a b e hA₀ i) (fm (𝒳.F n) (b.act (ee δ)) v) =
    fm (𝒳.F n) (a.act (ee δ)) (φ n _ _ (summandProjection₂ a b e hA₀ i) v) from H v
  intro v
  have h := coeffMap_comp_of_killed hP n hb hb ha ((b.act (ee δ)).restrictScalars A₀) (summandProjection₂ a b e hA₀ i) v
  rw [actπ a b e hA₀ he, coeffMap_comp_of_killed hP n hb ha ha, phi_lin hP n ha ha, phi_lin hP n hb hb] at h
  exact h.symm
omit he
theorem valueProjection_valueInclusion (i j : Fin k) v : valueProjection φ n P ee a b e hA₀ j (valueInclusion φ n P ee a b e hA₀ i v) = if i = j then v else 0 := by
  suffices H : ∀ v : ((𝒳.F n).obj (ModuleCat.of A a.X)).V, φ n _ _ (summandProjection₂ a b e hA₀ j) (φ n _ _ (summandInclusion a b e hA₀ i) v) = if i = j then v else 0 from H v
  intro v
  have h := coeffMap_comp_of_killed hP n ha hb ha (summandInclusion a b e hA₀ i) (summandProjection₂ a b e hA₀ j) v
  rw [prj_inc] at h
  by_cases hij : i = j
  · rw [if_pos hij] at h ⊢; rw [phi_lin hP n ha ha, functorMap_id_apply₃] at h; exact h.symm
  · rw [if_neg hij] at h ⊢; rw [coeffMap_zero_of_killed hP n ha ha] at h; exact h.symm
theorem sum_valueInclusion_valueProjection (w) : ∑ i, valueInclusion φ n P ee a b e hA₀ i (valueProjection φ n P ee a b e hA₀ i w) = w := by
  suffices H : ∀ w : ((𝒳.F n).obj (ModuleCat.of A b.X)).V, ∑ i, φ n _ _ (summandInclusion a b e hA₀ i) (φ n _ _ (summandProjection₂ a b e hA₀ i) w) = w from H w
  intro w
  have h := coeffMap_sum_of_killed hP n hb hb Finset.univ (fun i => summandInclusion a b e hA₀ i ∘ₗ summandProjection₂ a b e hA₀ i) w
  rw [sumιπ, phi_lin hP n hb hb, functorMap_id_apply₃] at h
  simp only [coeffMap_comp_of_killed hP n hb ha hb] at h
  exact h.symm
theorem valueProjection_smul_eq_shift (y : A) (hy : ∀ v i, e (y • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) (j : Fin k) w :
    valueProjection φ n P ee a b e hA₀ j (𝒳.s n y • w) = if h : (j : ℕ) = 0 then 0 else valueProjection φ n P ee a b e hA₀ ⟨j - 1, by omega⟩ w := by
  suffices H : ∀ w : ((𝒳.F n).obj (ModuleCat.of A b.X)).V, φ n _ _ (summandProjection₂ a b e hA₀ j) (𝒳.s n y • w) =
      if h : (j : ℕ) = 0 then 0 else φ n _ _ (summandProjection₂ a b e hA₀ ⟨j - 1, by omega⟩) w from H w
  intro w
  have h := coeffMap_comp_of_killed hP n hb hb ha ((y • LinearMap.id : b.X →ₗ[A] b.X).restrictScalars A₀) (summandProjection₂ a b e hA₀ j) w
  rw [shift_prj a b e hA₀ y hy, phi_lin hP n hb hb, 𝒳.smul n b.X y w] at h
  by_cases hj : (j : ℕ) = 0
  · rw [dif_pos hj] at h ⊢; rw [coeffMap_zero_of_killed hP n hb ha] at h; exact h.symm
  · rw [dif_neg hj] at h ⊢; exact h.symm
end values
section coch
variable {A Γ 𝒢 Tp Δ Yt : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [MulAction Γ Yt] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {A₀ : Subring A} {R₀ : ∀ n, Subring (R n)}
  (φ : ∀ n (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → (((𝒳.F n).obj X).V →+ ((𝒳.F n).obj Y).V)) (hP : PNat 𝒳 A₀ R₀ φ) (n : ℕ)
  (P : HeckeMonoidDatum Γ 𝒢 Tp) (ee : P.Δ →* Δ) (a b : FiniteCoefficientModule A Δ) {k : ℕ} (e : b.X ≃+ (Fin k → a.X))
  (hA₀ : ∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) (he : ∀ δ v, e (b.act δ v) = fun i => a.act δ (e v i))
  (ha : IsKilledByLevel (𝒳 := 𝒳) n a.X) (hb : IsKilledByLevel (𝒳 := 𝒳) n b.X) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Yt)
def inIMap (i : Fin k) : (indRep P (𝒳.F n) (restrictFiniteModule₂ ee a)).V →+ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b)).V :=
  inducedPointwiseMap₃ P (𝒳.F n) (valueInclusion φ n P ee a b e hA₀ i) (valueInclusion_act φ hP n P ee a b e hA₀ he ha hb i)
def inPMap (i : Fin k) : (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b)).V →+ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee a)).V :=
  inducedPointwiseMap₃ P (𝒳.F n) (valueProjection φ n P ee a b e hA₀ i) (valueProjection_act φ hP n P ee a b e hA₀ he ha hb i)
theorem inIMap_equivariant (i : Fin k) γ v : inIMap φ hP n P ee a b e hA₀ he ha hb i ((indRep P (𝒳.F n) (restrictFiniteModule₂ ee a)).ρ γ v) =
    (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b)).ρ γ (inIMap φ hP n P ee a b e hA₀ he ha hb i v) :=
  inducedPointwiseMap_indG P (𝒳.F n) _ _ (fun γ w => phRho hP n ha hb (summandInclusion a b e hA₀ i) γ w) γ v
theorem inPMap_equivariant (i : Fin k) γ v : inPMap φ hP n P ee a b e hA₀ he ha hb i ((indRep P (𝒳.F n) (restrictFiniteModule₂ ee b)).ρ γ v) =
    (indRep P (𝒳.F n) (restrictFiniteModule₂ ee a)).ρ γ (inPMap φ hP n P ee a b e hA₀ he ha hb i v) :=
  inducedPointwiseMap_indG P (𝒳.F n) _ _ (fun γ w => phRho hP n hb ha (summandProjection₂ a b e hA₀ i) γ w) γ v
def ciMap (i : Fin k) (j : ℕ) : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee a))).X j →+ (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b))).X j :=
  cochainPointwiseMap 𝒜.fr ℬ.fr (inIMap φ hP n P ee a b e hA₀ he ha hb i) (inIMap_equivariant φ hP n P ee a b e hA₀ he ha hb i) j
def cochainProjection (i : Fin k) (j : ℕ) : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b))).X j →+ (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee a))).X j :=
  cochainPointwiseMap 𝒜.fr ℬ.fr (inPMap φ hP n P ee a b e hA₀ he ha hb i) (inPMap_equivariant φ hP n P ee a b e hA₀ he ha hb i) j
theorem cochainProjection_ciMap (i i' : Fin k) j x : cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i' j (ciMap φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j x) =
    if i = i' then x else 0 := Subtype.ext (funext fun y => Subtype.ext (funext fun g => by
  show valueProjection φ n P ee a b e hA₀ i' (valueInclusion φ n P ee a b e hA₀ i ((x.1 y).1 g)) = ((if i = i' then x else 0 : (cyC 𝒜 ℬ _).X j).1 y).1 g
  rw [valueProjection_valueInclusion φ hP n P ee a b e hA₀ ha hb]
  split_ifs <;> rfl))
theorem sum_ciMap_cochainProjection j x : ∑ i, ciMap φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j (cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j x) = x :=
  Subtype.ext (funext fun y => Subtype.ext (funext fun g => by
  have h1 : ∀ (s : Finset (Fin k)) (f : Fin k → (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee b))).X j),
      (((∑ i ∈ s, f i).1 y).1 g) = ∑ i ∈ s, ((f i).1 y).1 g := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [h1]
  exact sum_valueInclusion_valueProjection φ hP n P ee a b e hA₀ ha hb ((x.1 y).1 g)))
theorem cochainProjection_d (i : Fin k) j x : cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i (j + 1) ((cyC 𝒜 ℬ _).d j x) =
    (cyC 𝒜 ℬ _).d j (cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j x) := (differential_cochainPointwiseMap _ _ _ _ j x).symm
theorem cochainProjection_smul (i : Fin k) j (c : MvPolynomial Tp (R n))
    (hc : ∀ v, inPMap φ hP n P ee a b e hA₀ he ha hb i (c • v) = c • inPMap φ hP n P ee a b e hA₀ he ha hb i v) x :
    cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j (c • x) = c • cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j x :=
  cochainPointwiseMap_smul _ _ _ _ j c hc x
theorem inPMap_C_smul (i : Fin k) (r : R n) (hr : r ∈ R₀ n) v :
    inPMap φ hP n P ee a b e hA₀ he ha hb i ((MvPolynomial.C r : MvPolynomial Tp (R n)) • v) = (MvPolynomial.C r : MvPolynomial Tp (R n)) • inPMap φ hP n P ee a b e hA₀ he ha hb i v := by
  exact (congrArg (inducedPointwiseMap₃ P (𝒳.F n) _ _) (indA_C P (𝒳.F n) r v)).trans
    ((inducedPointwiseMap_smul P (𝒳.F n) _ _ r (fun w => phi_R hP n hb ha (summandProjection₂ a b e hA₀ i) r hr w) v).trans (indA_C P (𝒳.F n) r _).symm)
theorem inPMap_X_smul (i : Fin k) (t : Tp) v :
    inPMap φ hP n P ee a b e hA₀ he ha hb i ((MvPolynomial.X t : MvPolynomial Tp (R n)) • v) = (MvPolynomial.X t : MvPolynomial Tp (R n)) • inPMap φ hP n P ee a b e hA₀ he ha hb i v := by
  exact (congrArg (inducedPointwiseMap₃ P (𝒳.F n) _ _) (LinearMap.congr_fun (indA_X P (𝒳.F n) (restrictFiniteModule₂ ee b) t) v)).trans
    ((inducedPointwiseMap_indU P (𝒳.F n) _ _ t v).trans (LinearMap.congr_fun (indA_X P (𝒳.F n) (restrictFiniteModule₂ ee a) t) _).symm)
omit [MulAction Γ Yt] in
theorem indRep_C_smul_val {M : FiniteCoefficientModule A P.Δ} (r : R n) (f : (indRep P (𝒳.F n) M).V) g :
    (((MvPolynomial.C r : MvPolynomial Tp (R n)) • f : (indRep P (𝒳.F n) M).V).1 g) = r • (f.1 g) :=
  congrArg (fun u : IndS P (𝒳.F n) M => u.1 g) (indA_C P (𝒳.F n) (M := M) r f)
theorem cochainProjection_smul_eq_shift (y : A) (hy : ∀ v i, e (y • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) (i : Fin k) j x :
    cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ i j ((MvPolynomial.C (𝒳.s n y) : MvPolynomial Tp (R n)) • x) =
      if h : (i : ℕ) = 0 then 0 else cochainProjection φ hP n P ee a b e hA₀ he ha hb 𝒜 ℬ ⟨i - 1, by omega⟩ j x :=
  Subtype.ext (funext fun y' => Subtype.ext (funext fun g => by
  show valueProjection φ n P ee a b e hA₀ i (((MvPolynomial.C (𝒳.s n y) : MvPolynomial Tp (R n)) • x.1 y' : (indRep P (𝒳.F n) _).V).1 g) = _
  rw [indRep_C_smul_val, valueProjection_smul_eq_shift φ hP n P ee a b e hA₀ ha hb y hy]
  split_ifs <;> rfl))
end coch
end IntegralDuality.PatchedVariableExtension
end
end
