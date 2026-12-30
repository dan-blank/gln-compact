module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational.StagesRelations
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem rename_aeval_int (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem map_specialize (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem specialize_rename_map (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, rename_aeval_int]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section Towers
variable {γ α β σ μ R : Type} [CommRing R]

def liftedRel (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ Extended α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_liftedRel (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (liftedRel den num e u a E mon q) =
      extendedRel (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : Extended α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ Extended α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hadd : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpow : ∀ (P : MvPolynomial (γ ⊕ Extended α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [liftedRel, extendedRel, hsub, hmul, hX, specialize_rename_map]
  · cases b <;> simp only [liftedRel, extendedRel, hsub, hmul, hpow, hX, specialize_rename_map]
  · simp only [liftedRel, extendedRel, hsub, hadd, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ Extended α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

end Towers

end AbcNumberFields.V.Rational.StagesRelations
