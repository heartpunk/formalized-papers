for f in Expr Maps Syntax Utils Traces TraceDL Programs Deterministic Operational ProgramDL; do
  rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/$f.v
done
