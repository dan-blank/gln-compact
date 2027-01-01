import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchedTower.Existence

/-! A crossed product whose cusps are marked by the cyclotomic character is a weakly marked one (`Arith.toWeak`), and a
tower over the weakly marked group is a tower over the original group (`towerOfWeak`). So the existence of a tower with a
branch point follows from the theorem for weak markings. -/

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
open CrossedProductTowers MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : L0.Ctx p}

/-- The cyclotomic character as the character of a weak marking. -/
def toWeak (A : L0.Arith X) : WeakMarkings.U.L0.Arith X :=
  { A with
    u := padicCyclotomicChar.comp A.G1.subtype
    u_cont := padicCyclotomicChar_cont.comp continuous_subtype_val
    u_in := fun _ _ => rfl }

/-- Both crossed products have the same elements and the same multiplication. -/
def toWeakGroup (A : L0.Arith X) : GroupCrossedProduct A →* WeakMarkings.U.CrossedProductTowers.CrossedProductGroup (toWeak A) where
  toFun e := ⟨e.left, e.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The same field with the same action, seen over the original crossed product. -/
def towerOfWeak {A : L0.Arith X} (T : WeakMarkings.U.CrossedProductTowers.Pre (toWeak A)) : Pre A where
  KK := T.KK
  E := T.E.comap (toWeakGroup A)
  act := T.act.comp ((toWeakGroup A).subgroupComap T.E)
  faith := fun e f h => Subtype.ext (GroupCrossedProduct.ext
    (congrArg (fun g => g.1.left) (T.faith h)) (congrArg (fun g => g.1.right) (T.faith h)))
  semi e := T.semi ⟨_, e.2⟩
  cont z := let ⟨N, U, hN, hU, h⟩ := T.cont z; ⟨N, U, hN, hU, fun e => h ⟨_, e.2⟩⟩
  img N hN := let ⟨U, hU, h⟩ := T.img N hN
    ⟨U, hU, fun σ hσ => let ⟨e, he⟩ := h σ hσ; ⟨⟨⟨e.1.left, e.1.right⟩, e.2⟩, he⟩⟩
  D_closed := T.D_closed
  fixX e := T.fixX ⟨_, e.2⟩
  fin := let ⟨B, h⟩ := T.fin; ⟨B, fun z hz => h z fun e => hz ⟨⟨e.1.left, e.1.right⟩, e.2⟩⟩
  ram := let ⟨S, h⟩ := T.ram
    ⟨S, fun O e h1 hne hO =>
      let ⟨O0, hS, d, hd⟩ := h O ⟨_, e.2⟩ h1 (fun he => hne (Subtype.ext (GroupCrossedProduct.ext
        (congrArg (fun g => g.1.left) he) (congrArg (fun g => g.1.right) he)))) hO
      ⟨O0, hS, ⟨⟨d.1.left, d.1.right⟩, d.2⟩, hd⟩⟩
  cusp O := let ⟨c, t, h⟩ := T.cusp O; ⟨c, t, fun e => h ⟨_, e.2⟩⟩

theorem crossedProduct_towerHasBranchPoint (p : ℕ) [Fact p.Prime] : L1.TowerHasBranchPoint p := fun X A c0 hc hn hN =>
  let ⟨T, hT, hB⟩ := WeakMarkings.U.BranchedTower.towerHasBranchPoint_holds₄ p X (toWeak A) c0 hc hn hN
  ⟨towerOfWeak T, hT, hB⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductBranchPoint
