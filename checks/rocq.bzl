"""Compile and validate first-party Rocq comparison proofs from a Lean export."""

def _rocq_comparison(ctx):
    output = ctx.actions.declare_directory(ctx.label.name + ".receipt")
    ctx.actions.run(
        executable = ctx.attr.tools + "/bin/bash",
        inputs = depset(
            [ctx.file.export, ctx.file.verify, ctx.file.script] +
            ctx.files.sources + ctx.files.upstream,
        ),
        outputs = [output],
        arguments = [
            ctx.file.script.path,
            output.path,
            ctx.file.export.path,
            ctx.attr.paper,
            ctx.attr.tools,
            ctx.attr.lean,
        ],
        env = {"PATH": ctx.attr.tools + "/bin"},
        mnemonic = "RocqComparison",
        progress_message = "Checking " + ctx.attr.paper + " comparison proofs",
        # The pinned Rocq dependency closure is supplied by local Nix, not
        # installed in the existing Lean worker image.
        execution_requirements = {"no-remote": "1"},
    )
    return [DefaultInfo(files = depset([output]))]

rocq_comparison = rule(
    implementation = _rocq_comparison,
    attrs = {
        "paper": attr.string(mandatory = True),
        "export": attr.label(mandatory = True, allow_single_file = True),
        "sources": attr.label_list(allow_files = True, mandatory = True),
        "upstream": attr.label_list(allow_files = [".v"], mandatory = True),
        "verify": attr.label(mandatory = True, allow_single_file = True),
        "script": attr.label(mandatory = True, allow_single_file = True),
        "tools": attr.string(mandatory = True),
        "lean": attr.string(mandatory = True),
    },
)
