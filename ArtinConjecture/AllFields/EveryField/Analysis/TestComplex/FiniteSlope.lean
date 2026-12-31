import ArtinConjecture.AllFields.EveryField.Analysis.Slope.ComparisonMap
import ArtinConjecture.AllFields.EveryField.Analysis.Slope.CriticalModule
import ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Places
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ)

theorem good_rows' {R : Type} [CommRing R] (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (nil : IsNilpotent (p : R)) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : V.Good fun u => .rows' (𝒲 u) (k u) (j u) :=
  SmallSlope.good fun u => ((SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)).nice (k u) (j u) nil :)

variable {R : ℕ → Type} [∀ n, CommRing (R n)] (nil : ∀ n, IsNilpotent (p : R n)) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (w : StageRingProduct R) (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1)
include nil

section
variable {𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N} {B : ∀ u, GL (Fin N) (V.𝒦 u) → Matrix (∀ σ, (𝒲 u σ).d) (∀ σ, (𝒲 u σ).d) (NormalClosureIntegers (V.𝒦 u))} (h : ∀ u, SmallSlope.IsExtendedAlgebraicAction (𝒲 u) (B u))
include h

theorem isTest_mat (l) : Sh.IsTest p V.set fun i => ((Kos.cones l).obj (V.ops (fun u => SmallSlope.mat (k u) (j i u) (B u)) e (x i))).C :=
  have n (i u) := (h u).nice (k u) (j i u) (nil _)
  SmallSlope.isTest_cones e x (fun i => SmallSlope.good (n i)) (fun i u => (n i u).free) (fun u => ((h u).mod_p (k u)).mono fun _ h i => h (j i u)) l

theorem isSlope_mat (l) : IsSlope p V.set 1 fun i => ((Kos.cones l).obj (V.ops (fun u => SmallSlope.mat (k u) (j i u) (B u)) e (x i))).C :=
  SmallSlope.isSlope_cones e x (fun i => SmallSlope.good fun u => (h u).nice (k u) (j i u) (nil _)) (fun _ _ u => SmallSlope.HasRankLeModulo.pi (α := ∀ σ, (𝒲 u σ).d) _) l
end

theorem isTest_koszul_cones_critical (hp : 2 < p) (l) : Sh.IsTest p V.set fun i => ((Kos.cones l).obj (V.ops (V.crit 𝒱 k (j i) (w i)) e (x i))).C :=
  have n (i) := SmallSlope.nice_crit V 𝒱 k hp (nil _) (j i) (w i)
  SmallSlope.isTest_cones e x (fun i => SmallSlope.good (n i)) (fun i u => (n i u).free) (fun u => (SmallSlope.crit_mod 𝒱 hp (V.s u) (k u)).mono fun _ h i => h (j i u) (w i)) l

theorem isTest_ind_rows' (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : Sh.IsTest p V.set fun i => one.obj (V.ind fun u => .rows' (𝒲 u) (k u) (j i u)) :=
  (V.isTest_mat k 0 nil j 0 (fun u => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)) [] :)
theorem isSlope_ind_rows' (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : IsSlope p V.set 1 fun i => one.obj (V.ind fun u => .rows' (𝒲 u) (k u) (j i u)) :=
  (V.isSlope_mat k 0 nil j 0 (fun u => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)) [] :)

theorem isTest_alg : Sh.IsTest p V.set fun i => V.test (V.alg 𝒱 k (j i)) e (x i) := (V.isTest_mat k e nil j x (fun _ => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => 𝒱) Finset.univ.toList :)
theorem isTest_crit (hp : 2 < p) : Sh.IsTest p V.set fun i => V.test (V.crit 𝒱 k (j i) (w i)) e (x i) := V.isTest_koszul_cones_critical 𝒱 k e nil j w x hp Finset.univ.toList
theorem isSlope_alg : IsSlope p V.set 1 fun i => V.test (V.alg 𝒱 k (j i)) e (x i) := (V.isSlope_mat k e nil j x (fun _ => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => 𝒱) Finset.univ.toList :)
theorem isSlope_crit (hp : 2 < p) (hN : 2 ≤ N) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => V.test (V.crit 𝒱 k (j i) (w i)) e (x i) := 
  have ⟨_, cp⟩ := SmallSlope.cpt_crit V 𝒱 k hp nil j w
  SmallSlope.isSlope_test e x (fun i => V.good_crit 𝒱 k (j i) hp (nil _) (w i)) (a := ⟨1, hN⟩) cp hx

theorem isSlope_toCrit (hp : 2 < p) (hN : 2 ≤ N) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => CochainComplex.mappingCone (V.toCrit e (x i) 𝒱 k (j i)) :=
  have ⟨_, cp⟩ := SmallSlope.cpt_crit V 𝒱 k hp nil j fun _ => 0
  (SmallSlope.isSlope_cone e x (fun i => V.good_alg 𝒱 k (j i) (nil _)) (fun i => V.good_crit 𝒱 k (j i) hp (nil _) 0) (a := ⟨1, hN⟩)
    (fun _ u => ⟨_, fun _ => SmallSlope.HasRankLeModulo.pi (α := Emb p (V.𝒦 u) → 𝒱.d) _⟩) cp hx fun i => V.ofRow_act 𝒱 k (j i) hp :)

end ArtinAllFields.EF.An.Places
