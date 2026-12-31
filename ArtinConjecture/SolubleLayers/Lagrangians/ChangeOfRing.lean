import ArtinConjecture.SolubleLayers.Lagrangians.Pfaffian
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T
open Finset
variable {ι A A' : Type} [LinearOrder ι] [CommRing A] [CommRing A'] {P P' F : Finset ι → A} {n r d : ℕ}

lemma IsSystem.map (h : IsSystem P) (f : A →+* A') : IsSystem (f ∘ P) := fun J hJ => by simp [h J hJ]
lemma Wick.map (h : Wick P) (f : A →+* A') : Wick (f ∘ P) := fun Q a b q c => by simpa using congrArg f (h Q a b q c)
lemma Within.map (h : Within r P' P) (f : A →+* A') : Within r (f ∘ P') (f ∘ P) :=
  fun Q a b => by simpa using congrArg f (h Q a b)

lemma red_eq_zero {x : A} : red n x = 0 ↔ (n : A) ∣ x := Ideal.Quotient.eq_zero_iff_dvd _ _
def redMap (n : ℕ) (f : A →+* A') : A ⧸ Ideal.span {(n : A)} →+* A' ⧸ Ideal.span {(n : A')} :=
  Ideal.quotientMap _ f (by simp [Ideal.span_le])

lemma KatzPair.map (h : KatzPair n r P P') (f : A →+* A') : KatzPair n r (f ∘ P) (f ∘ P') :=
  ⟨h.sys.map f, h.sys'.map f, h.wick.map (redMap n f), h.wick'.map (redMap n f), h.rank.map (redMap n f)⟩
lemma Triple.map (h : Triple n r d P P' F) (f : A →+* A') : Triple n r d (f ∘ P) (f ∘ P') (f ∘ F) :=
  ⟨h.toKatzPair.map f, h.sysF.map f, h.cross.map (redMap n f), h.cross'.map (redMap n f)⟩
section Products
variable {κ : Type} {B : κ → Type} [∀ i, CommRing (B i)] {P P' F : ∀ i, Finset ι → B i}
lemma sum_red_pi (Q : Finset ι) (S : Finset (Finset ι))
    (h : ∀ i, ∑ J ∈ S, sg Q J • ((red n ∘ P' i) (Q \ J) * (red n ∘ P i) J) = 0) :
    ∑ J ∈ S, sg Q J • ((red n ∘ fun J i => P' i J) (Q \ J) * (red n ∘ fun J i => P i J) J) = 0 := by
  simp only [Function.comp, ← map_mul, ← map_zsmul, ← map_sum, red_eq_zero] at h ⊢
  choose c hc using h
  exact ⟨c, funext fun i => by simpa using hc i⟩
lemma KatzPair.pi (h : ∀ i, KatzPair n r (P i) (P' i)) : KatzPair n r (fun J i => P i J) (fun J i => P' i J) :=
  ⟨fun J a => funext fun i => (h i).sys J a, fun J a => funext fun i => (h i).sys' J a,
    fun Q a b q c => sum_red_pi _ _ fun i => (h i).wick Q a b q c,
    fun Q a b q c => sum_red_pi _ _ fun i => (h i).wick' Q a b q c, fun Q a b => sum_red_pi _ _ fun i => (h i).rank Q a b⟩
lemma Triple.pi (h : ∀ i, Triple n r d (P i) (P' i) (F i)) :
    Triple n r d (fun J i => P i J) (fun J i => P' i J) (fun J i => F i J) :=
  ⟨.pi fun i => (h i).toKatzPair, fun J a => funext fun i => (h i).sysF J a,
    fun Q a b => sum_red_pi _ _ fun i => (h i).cross Q a b, fun Q a b => sum_red_pi _ _ fun i => (h i).cross' Q a b⟩
lemma HasThreeRoots.pi {e : ι → ℤˣ} (h : ∀ i, HasThreeRoots n r d e (P i) (P' i) (F i)) :
    HasThreeRoots n r d e (fun J i => P i J) (fun J i => P' i J) (fun J i => F i J) := by
  choose a b c h k using h
  exact ⟨_, _, _, .pi h, fun J => ⟨funext fun i => (k i J).1, funext fun i => (k i J).2.1, funext fun i => (k i J).2.2⟩⟩
end Products

lemma HasThreeRoots.map {e : ι → ℤˣ} (h : HasThreeRoots n r d e P P' F) (f : A →+* A') :
    HasThreeRoots n r d e (f ∘ P) (f ∘ P') (f ∘ F) := by
  obtain ⟨a, b, c, h, k⟩ := h
  exact ⟨_, _, _, h.map f, fun J => by simp only [Function.comp, ← map_pow, k J, map_zsmul, and_self]⟩
variable [Fintype ι]
end ArtinSoluble.T
