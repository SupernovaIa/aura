//! Says with `cfg(native)` whether Aura writes machine code for the target
//! (D27, D29). Elsewhere, the VM runs the programs.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(native)");
    println!("cargo::rerun-if-changed=build.rs");
    let target = |what: &str| std::env::var(format!("CARGO_CFG_TARGET_{}", what)).unwrap_or_default();
    match (target("OS").as_str(), target("ARCH").as_str()) {
        ("macos", "aarch64" | "x86_64") | ("linux", "x86_64") => println!("cargo::rustc-cfg=native"),
        _ => {}
    }
}
