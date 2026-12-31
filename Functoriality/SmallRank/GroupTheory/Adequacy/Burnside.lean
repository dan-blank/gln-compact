import Functoriality.SmallRank.GroupTheory.Adequacy.Defs
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.BurnsideAndUltralimits
variable {m : ℕ} {A : Type} [Field A] [IsAlgClosed A]

theorem schur_gen (hm : 0 < m) {H : Subgroup (GL (Fin m) A)}
    (h : ∀ V : Submodule A (Fin m → A), (∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (X : Matrix (Fin m) (Fin m) A) (e : ∀ g ∈ H, X * g.val = g.val * X) : ∃ a : A, X = a • 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨a, ?_⟩
  have hev : (X - a • 1) *ᵥ v = 0 := by
    have := hv.apply_eq_smul
    simp only [Matrix.toLin'_apply] at this
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, this]
  have st : ∀ g ∈ H, ∀ w ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)),
      g.val *ᵥ w ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)) := fun g hg w hw => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, show (X - a • 1) * g.val = g.val * (X - a • 1) by
      simp [sub_mul, mul_sub, e g hg], ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  rcases h _ st with h1 | h1
  · exfalso
    have : v ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hev
    rw [h1] at this
    exact hv.2 (by simpa using this)
  · have h2 := LinearMap.ker_eq_top.1 h1
    exact sub_eq_zero.1 (Matrix.toLin'.injective (h2.trans (map_zero _).symm))

theorem burnside_span_eq_top_of_irreducible (hm : 0 < m) {H : Subgroup (GL (Fin m) A)}
    (h : ∀ V : Submodule A (Fin m → A), (∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Subalgebra A (Module.End A (Fin m → A)) :=
    Algebra.adjoin A ((fun g : GL (Fin m) A => Matrix.toLin' g.val) '' (H : Set (GL (Fin m) A)))
  have hS : ∀ g ∈ H, Matrix.toLin' g.val ∈ S := fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have : IsSimpleModule S (Fin m → A) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h (V.restrictScalars A) (fun g hg v hv => V.smul_mem ⟨_, hS g hg⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin m → A)) (Fin m → A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have key : ∀ f : Module.End A (Fin m → A), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → A)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := schur_gen hm h (LinearMap.toMatrix' (c.restrictScalars A)) fun g hg => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g hg⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ H, ∀ Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))),
      g.val * Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) :=
    fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, H.mul_mem hg hg', by simp⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) A) ∈
      Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) :=
    Submodule.subset_span ⟨1, H.one_mem, by simp⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))),
      LinearMap.toMatrix' f * Y ∈
        Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

end AutomorphyLifting.Q.BurnsideAndUltralimits

end
end
