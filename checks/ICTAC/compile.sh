for f in Expr Syntax Maps Limits BigStep; do rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/$f.v; done
rocq c Compat.v
rocq c -w -deprecated -Q upstream BigStepSymbEx -require-import Compat upstream/SmallStep.v
rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/Correspondence.v
rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/Direct.v
rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/BigStepExamples.v
