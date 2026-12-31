"""Per-paper static validation with the pinned upstream Python tools."""

def _metadata(ctx):
    result = ctx.actions.declare_file(ctx.label.name + ".ok")
    # Validate exactly the staged sources. No network, Git or Lake discovery.
    ctx.actions.run(
        executable = "/bin/sh",
        arguments = [
            "-ec",
            """
python=$1
"$python" -B paper-validation/formalization_yaml.py validate "$2"
out=$3
shift 3
"$python" -B paper-validation/check_source_options.py "$@"
printf 'validated\\n' > "$out"
""",
            "metadata",
            ctx.attr.python,
            ctx.file.metadata.path,
            result.path,
        ] + [src.path for src in ctx.files.sources],
        inputs = ctx.files.scripts + ctx.files.sources + [ctx.file.metadata],
        outputs = [result],
        mnemonic = "PaperMetadata",
        progress_message = "Checking metadata and source options for %{label}",
        execution_requirements = {"no-remote": "1"},
    )
    return [DefaultInfo(files = depset([result]))]

paper_metadata = rule(
    implementation = _metadata,
    attrs = {
        "metadata": attr.label(mandatory = True, allow_single_file = True),
        "scripts": attr.label_list(allow_files = True, mandatory = True),
        "sources": attr.label_list(allow_files = [".lean"], mandatory = True),
        "python": attr.string(mandatory = True),
    },
)
