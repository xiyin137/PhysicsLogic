import PhysicsLogic.PaperLogic.Basic

/-!
# Source Locators

Source locators separate what a paper directly says from normalized,
interpreted, or imported material.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure CitationKey where
  value : String
deriving DecidableEq, Repr, Inhabited

inductive SourceRelation where
  | directStatement
  | paraphrase
  | normalizedFormalStatement
  | formalizerInterpretation
  | importedLiterature
  | readingNoteIndex
deriving DecidableEq, Repr

structure PaperRecord where
  id : PaperId
  citationKey : CitationKey
  title : String
  authors : List String
  year : Nat
  venue : Option String := none
  sourcePath : Option String := none
  notePath : Option String := none
  summary : String
deriving Repr

structure SourceLocator where
  paper : PaperId
  relation : SourceRelation
  sectionName : Option String := none
  subsection : Option String := none
  theoremLabel : Option String := none
  definitionLabel : Option String := none
  equationLabel : Option String := none
  page : Option String := none
  notePath : Option String := none
  description : String
deriving Repr

def SourceLocator.isDirect (loc : SourceLocator) : Prop :=
  loc.relation = SourceRelation.directStatement

def sourcePage
    (paper : PaperId) (relation : SourceRelation)
    (page description : String) : SourceLocator :=
  { paper := paper, relation := relation, page := some page,
    description := description }

def sourceSection
    (paper : PaperId) (relation : SourceRelation)
    (sectionName description : String) : SourceLocator :=
  { paper := paper, relation := relation, sectionName := some sectionName,
    description := description }

end PhysicsLogic.PaperLogic
