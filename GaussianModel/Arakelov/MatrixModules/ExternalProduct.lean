import GaussianModel.Arakelov.MatrixModules.ProductBases

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Finset RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod Legs
open GaussianVarieties.Jets (box_induction)
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
variable {τ : Scale} {k K O Λ Λ' : Type} [CommRing k] [Countable k] [Ring K] [Ring O] [Fintype Λ] [Fintype Λ'] {X Y Y' W : Variety k} [X.Projective] [Y.Projective] [Y'.Projective]
  [W.Projective] {r : ℕ}

def Layout.join (L : Layout Λ) (l : Λ' ↪ Site) : Λ ⊕ Λ' ↪ Site := ⟨_, L.legs.injective.sumElim (l.trans L.spare).injective fun _ _ => L.ne _ _⟩

section
variable {A B : Type} [CommRing A] [CommRing B] {U V U' V' : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (U' i)] [∀ i, Fintype (V' i)]
  (P : Place Λ U) (Q : Place Λ V)

theorem Place.stage_map (l i) (φ : A →+ B) (f : Matrix _ _ A) (p q) : Rows.map φ (P.stage l Q i (f.map Rows.scalar) p q) = P.stage l Q i ((f.map φ).map Rows.scalar) p q := by
  simp only [stage_apply, map_sum, apply_ite (Rows.map φ), map_zero]
  congr! 3
  ext x y
  simp only [Matrix.map_apply, ← (Rows.commute_scalar _ _).eq]
  simp [Rows.mul_row, unit, Rows.shift_single]; split_ifs <;> classical simp [Finsupp.single_apply, apply_ite φ]

theorem Place.mat_mapRing (l) (φ : A →+* B) (f : ∀ i, Matrix _ _ A) (p q) : mapRing (fun _ => φ) (P.mat l Q f p q) = P.mat l Q (f · |>.map φ) p q :=
  mk_congr fun i => P.stage_map Q l i φ.toAddMonoidHom ..

end

namespace Digit

namespace Bases
variable (B : Bases Λ Y)

def push (a b : Y.G) : (X.prod Y).A →+ Matrix (B.frame.V a) (B.frame.V b) X.A := (B.frame.push a b).comp (flip X Y).ring.toAddMonoidHom

variable (L : Layout Λ) (T : (adm τ X).graded.Mod K) {a a' : X.G} {b b' : Y.G}

end Bases

structure Carries (ρ : Action O (Admissible (τ := τ) (R := k))) (T : (adm τ X).graded.Mod K) where
  op (a : X.G) : Oᵐᵒᵖ →+* Module.End K (T a)
  legs {x} : x ∈ sized Admissible → ∀ a, T.act a a (mapRing (fun _ => algebraMap k X.A) x) = op a (.op (ρ.op x))
  const (a b f t m) : op b t (T.act a b (const f) m) = T.act a b (const f) (op a t m)

namespace Carries
variable {ρ : Action O (Admissible (τ := τ) (R := k))} {T : (adm τ X).graded.Mod K} (o : Carries ρ T)

abbrev value (a : X.G) : Value O K := ⟨T a, o.op a⟩

theorem mat {U V : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] (l) (P : Place Λ U) (Q : Place Λ V) {f} (h : Entries Admissible f) (a) :
    T.mat a a (P.mat l Q fun i => (f i).map (algebraMap k _)) = (o.value a).mat (ρ.mat l P Q f) :=
  congrArg LinearMap.pi (funext fun q => sum_congr rfl fun p _ => by rw [← Place.mat_mapRing, o.legs (P.mat_mem Q h ..)]; rfl)

end Carries
end Digit
end Arakelov
