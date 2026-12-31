import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
section one
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} (D : Lev G)
def _root_.ArtinGalois.Z.Lev.Scal (e : D.GradedEndomorphismCoordinates ℂ_[p]) : Prop := (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧ D.Chain (RingHom.id _) e ∧
  ∀ y π, D.OccursInComplex (RingHom.id _) y π → ∃ s, D.Acts (RingHom.id _) e y π s
end one
section fam
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
structure FamilyComplexes (star : Bool) (Mx : Set QPlace) (S' T' : ℕ → Set QPlace) where
  G : ℕ → Geo B star Mx
  D : ∀ m, Lev (G m)
  y : (A →+* Ultra ℂ_[p]) → ∀ m, (D m).R →+* ℂ_[p]
  mod : ∀ᶠ m in NatHyperfilter, (G m).S = S' m ∧ (G m).T = T' m
  occ : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (D m).OccursInComplex (RingHom.id _) (y x m) (X.π x m)
  f4 : ∀ e : ∀ m, (D m).GradedEndomorphismCoordinates ℂ_[p], (∀ᶠ m in NatHyperfilter, (D m).Scal (e m)) → ∃ a : A, ∀ x ∈ X.pts, ∀ s : ℕ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, (D m).Acts (RingHom.id _) (e m) (y x m) (X.π x m) (s m)) → HasLim s (x a)
def Patched : Prop := ∀ star S (G : ℕ → Subgroup GQ) S' T', IsLevel L S → X.S₀ ⊆ S → IsFieldSeq L.toSubgroup G →
  IsSetSeq S S' → (∀ᶠ m in NatHyperfilter, B.IsModulus star (G m) (S' m) (T' m)) → Nonempty (FamilyComplexes X star ∅ S' T')
def IsCommensurableToTensorLattice {F : Flip B} (G : Geo B false F.mixed) (res : PadicHodge.Γ p →* GQ) (l : LocDat p) (g : Fin l.n → GQ) (e : ℕ) : Prop :=
  ∃ (nd : ℕ) (V : FiniteAdelicGeneralLinear₂ G.K G.N → Matrix (Fin nd) (Fin nd) ℂ_[p]) (lat : IsLat B.ι G.k G.O V)
    (M : Matrix (Fin G.nd) (Fin nd) ℂ_[p]) (M' : Matrix (Fin nd) (Fin G.nd) ℂ_[p]),
    Geo.Loc F ({ G with nd := nd, V := V, lat := lat } : Geo B false F.mixed) res l g ∧ (∀ i j, M i j ∈ G.O ∧ M' j i ∈ G.O) ∧
    M * M' = (p : ℂ_[p]) ^ e • 1 ∧ M' * M = (p : ℂ_[p]) ^ e • 1 ∧ ∀ u, G.V u * M = M * V u
def PatchedF (F : Flip B) : Prop := ∀ res, IsRes B.ι res → ∃ (l : LocDat p) (g : Fin l.n → GQ) (e : ℕ), ∀ S S', IsLevel L S →
  X.S₀ ⊆ S → IsSetSeq S S' → ∃ c : FamilyComplexes X false F.mixed S' fun _ => B.P false, ∀ᶠ m in NatHyperfilter, IsCommensurableToTensorLattice (c.G m) res l g e
variable (𝒞 : Coeffs B) (F : Flip B)
def IsAbelianLocallyUnramifiedFn (S : Set (Place p)) (f : L.toSubgroup → ℤ_[p]) : Prop := Continuous f ∧ (∀ g a b, f (g * (a * b)) = f (g * (b * a))) ∧
  ∀ w ∉ S, ∀ g i : L.toSubgroup, ↑i ∈ w.I → f (g * i) = f g
def Expands {n : ℕ} (S : Set (Place p)) (u : L.toSubgroup → PadicAlgCl p) (a : Fin n → PadicAlgCl p)
    (f : Fin n → L.toSubgroup → ℤ_[p]) : Prop := (∀ j, IsAbelianLocallyUnramifiedFn S (f j)) ∧ ∀ g, u g = ∑ j, a j * algebraMap ℚ_[p] _ (f j g : ℚ_[p])
def comp (res : PadicHodge.Γ p →* GQ) {l : LocDat p} (g : Fin l.n → GQ) (χ : Twist L) : l.Ch := fun w s =>
  if h : ofAbsGaloisRat p ((g w)⁻¹ * res s * g w) ∈ L then χ ⟨_, h⟩ else 1
structure Sec (k : GQ → Finset ℤ) where
  c : ℂ_[p] →+* 𝒞.C
  fits : Fits 𝒞.bd B.ι c
  res : PadicHodge.Γ p →* GQ
  isRes : IsRes B.ι res
  l : LocDat p
  g : Fin l.n → GQ
  v : LocVec 𝒞.bd c l
  deg : l.f = resDeg F.k F.v
  mem : ∀ w, g w ∈ F.embeddingsOver₂ (if l.up w then F.τ₀ else Qb.conj * F.τ₀)
  grp : ∀ w s, s ∈ l.H w ↔ ofAbsGaloisRat p ((g w)⁻¹ * res s * g w) ∈ L
  rep : ∀ x ∈ F.embeddingsOver₂ F.τ₀ ∪ F.embeddingsOver₂ (Qb.conj * F.τ₀), ∃ w s h, ofAbsGaloisRat p h ∈ L ∧ x = res s * g w * h
  wts : ∀ w s, l.k w s = k (res s * g w)
  const : ∀ o ∈ l.O, ∃ b, X.IsConst 𝒞 b (c o)
  z : ℕ → Aˣ
  b : ℕ → L.toSubgroup
  zval : ∀ n, ∃ (β : ℕ → GQ) (u : ℤ_[p]ˣ), ofSeq p β ∈ L ∧ ∀ x ∈ X.pts, ∀ ω : ℕ → GQ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, IsCC B.ι (X.π x m) (ω m)) → ∃ w, HasLim (fun m => ω m (β m)) w ∧ x (z n) = ofZp p u * w
  φ : Set (Place p) → v.I → (L.toSubgroup → ℤ_[p]) → A
  add : ∀ S i f f', IsAbelianLocallyUnramifiedFn S f → IsAbelianLocallyUnramifiedFn S f' → φ S i (f + f') = φ S i f + φ S i f'
  smul : ∀ S i f (a : ℤ_[p]) (b : A), IsAbelianLocallyUnramifiedFn S f → (∀ x ∈ X.pts, x b = ofZp p a) → φ S i (a • f) = b * φ S i f
  val : ∀ S, IsLevel L S → X.S₀ ⊆ S → ∀ (n : ℕ) τ, F.OfType n τ → ∀ x ∈ X.pts, ∀ S' (χ : Twist L) π', IsSetSeq S S' →
    F.IsCrit τ (X.π x) S' χ π' → ∀ (r : ℕ) (a : Fin r → PadicAlgCl p) f, Expands S (fun g => χ g) a f →
    ∃ V, HasLim (fun m => F.Val τ (π' m) (S' m)) V ∧
      HasSum (fun i => (∑ j, algebraMap ℂ_[p] _ (a j : ℂ_[p]) * x (φ S i (f j))) * 𝒞.emb (v.t n (comp res g χ) i))
        (x (z n) * algebraMap ℂ_[p] _ ((χ (b n) : PadicAlgCl p) : ℂ_[p]) * V)
variable {X 𝒞 F}
def Formula {k : GQ → Finset ℤ} (s : Sec X 𝒞 F k) (Θ : Flipped X 𝒞 F k) (n : ℕ) (τ : GQ) : Prop :=
  ∀ S (χ : Twist L), IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ → ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p,
  Continuous f → ∀ (r : ℕ) (a : Fin r → PadicAlgCl p) u, Expands S (fun g => χ g * f (toCl _ _ g)) a u →
  ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → HasSum (fun i => (∑ j, a j • y (s.φ S i (u j))) * s.v.t n (comp s.res s.g χ) i)
    ((χ (s.b n) : PadicAlgCl p) • Θ.val (fun a => y (s.z n * a)) τ S χ fun g => f (toCl _ _ (s.b n * g)))
end fam
def AllF (P : ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (𝒞 : Coeffs B) (F : Flip B) (L : LimitField p) (A : Type) [CommRing A],
    Family B L A → (GQ → Finset ℤ) → Prop) : Prop := ForallPadicBases fun p _ B => ∀ (𝒞 : Coeffs B) (F : Flip B) (L : LimitField p)
  (A : Type) [CommRing A] (X : Family B L A) (k : GQ → Finset ℤ), X.Flippable 𝒞 F k → P p B 𝒞 F L A X k

def Meas : Prop := TwEx → LamEx → Dens → ForallPadicBases fun p _ B => KatzOp B → OneFormMeasureTheorem B → ∀ (L : LimitField p) (A : Type) [CommRing A]
  (X : Family B L A), Patched X → X.HasMeasures
def Red : Prop := AllF fun _ _ _ 𝒞 _ _ A _ X _ => ∀ (I : Type) (r : I → 𝒞.C) (a : I → A) (d : A), d ∈ nonZeroDivisors A →
  (∃ M, ∀ i, ‖r i‖ ≤ M) → (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in cofinite,
    a i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n ∨ ‖r i‖ ≤ ε) →
  (∀ x ∈ X.pts, x d ≠ 0 → HasSum (fun i => 𝒞.emb (r i) * x (a i)) 0) →
  ∀ (J : Type) [NormedAddCommGroup J] [NormedSpace 𝒞.C J] (y : A → J), X.IsLin 𝒞 y → HasSum (fun i => r i • y (a i)) 0
end ArtinGalois.ZZ
