use uagl_aarch64_assembler::assemble_file;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 1 {
        let src_path = &args[1];
        let mut out_path = std::path::PathBuf::from(src_path);
        out_path.set_extension("s");
        match assemble_file(src_path, &out_path.to_string_lossy()) {
            Ok(r) => println!("Output: {} ({} lines)", r.out, r.lines_out),
            Err(e) => {
                eprintln!("Error: {}", e);
                std::process::exit(1);
            }
        }
    } else {
        eprintln!("usage: uagl-asm FILE.uagl");
        std::process::exit(2);
    }
}
