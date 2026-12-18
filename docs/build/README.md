# Chemlib API · doc-gen4

```sh
# From the repository root
lake exe cache get
lake build
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs
```

[docs-and-release.yml](../../.github/workflows/docs-and-release.yml) · `workflow_dispatch` / `v*` tags

`docs/build/.lake/build/doc` → `actions/upload-pages-artifact` → `actions/deploy-pages` → GitHub Pages
